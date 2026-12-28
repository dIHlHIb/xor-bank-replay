"""Count and evaluate every LUT in each base-to-mask network (Python 3.10+)."""
import csv
from functools import cache
import json
import os
from pathlib import Path
import subprocess
import tempfile

from bank_replay import Planner, fold_columns

N = 15
TOPS = ("split_replay", "lane_replay", "end_replay")


def reference(m, k):
    """Use actual word addresses for both the priority mask and the legality test."""
    b = 1 << m
    step = 1 << k
    starts = (1 << N) - (b - 1) * step
    planner = Planner(fold_columns(N, m), m, k)
    table = []
    for addr in range(1 << N):
        bank = 0
        for shift in range(0, N, m):
            bank ^= (addr >> shift) & (b - 1)
        table.append(bank)

    # Pack one truth table per output bit, bit a for address a.
    rows = {top: [bytearray((starts + 7) // 8) for _ in range(b)] for top in TOPS}
    for a in range(starts):
        seq = table[a:a + b * step:step]
        seen, later = set(), 0
        for i, bank in enumerate(seq):
            if bank in seen:
                later |= 1 << i
            seen.add(bank)
        r = (a >> k) % b
        split = (1 << (b - r)) - 1 if 2*r >= b else ((1 << r) - 1) << (b - r)
        end = planner.plan(a).mask(b)
        for top, mask in zip(TOPS, (split, later, end)):
            issued, deferred = set(), set()
            for i, bank in enumerate(seq):
                if mask & (1 << i):
                    deferred.add(bank)
                    rows[top][i][a // 8] |= 1 << (a % 8)
                else:
                    issued.add(bank)
            assert len(issued) + len(deferred) == b, (top, m, k, a)
            if top != "split_replay":
                assert issued == seen, (top, m, k, a)
    return starts, {top: [int.from_bytes(col, "little") for col in cols]
                    for top, cols in rows.items()}


def measure(module, starts, expected):
    """Evaluate LUTs bitwise across the entire domain while measuring depth."""
    ports = module["ports"]
    assert set(ports) == {"base", "replay"}
    inputs, outputs = ports["base"]["bits"], ports["replay"]["bits"]
    assert len(inputs) == N and len(outputs) == len(expected)
    full = (1 << starts) - 1
    values = {"0": 0, "1": full}
    for j, net in enumerate(inputs):
        half = 1 << j
        # 2^N is a multiple of the period. Repeat runs of zeros then ones.
        repeat = ((1 << (1 << N)) - 1) // ((1 << (2*half)) - 1)
        values[net] = (repeat * (((1 << half) - 1) << half)) & full

    drivers = {}
    for cell in module["cells"].values():
        conn = cell["connections"]
        if cell["type"] == "$scopeinfo" and not conn:
            continue
        assert cell["type"] == "$lut", cell["type"]
        y, = conn["Y"]
        pins = conn["A"]
        lut = cell["parameters"]["LUT"]
        assert y not in drivers and y not in values
        assert 1 <= len(pins) <= 4 and len(lut) == 1 << len(pins)
        assert set(lut) <= {"0", "1"}
        drivers[y] = pins, int(lut, 2)

    visited = set()

    @cache
    def evaluate(net):
        if net in values:
            return 0, values[net]
        pins, lut = drivers[net]
        args = [evaluate(pin) for pin in pins]
        visited.add(net)
        result = 0
        for entry in range(1 << len(pins)):
            if (lut >> entry) & 1:
                term = full
                for j, (_, bits) in enumerate(args):
                    term &= bits if (entry >> j) & 1 else ~bits
                result |= term
        return 1 + max(depth for depth, _ in args), result

    levels = 0
    for i, net in enumerate(outputs):
        depth, bits = evaluate(net)
        diff = bits ^ expected[i]
        if diff:
            raise AssertionError(f"output {i} differs at base {(diff & -diff).bit_length()-1}")
        levels = max(levels, depth)
    assert visited == set(drivers), "unused logic"
    return len(drivers), levels


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization")
    yosys = os.environ.get("YOSYS", "yosys")
    subprocess.run([yosys, "-V"], check=True)
    with open("synthesis.csv", newline="") as f:
        records = list(csv.DictReader(f))
    observed = []
    for m in (3, 4, 5):
        for k in (0, 2):
            starts, truth = reference(m, k)
            for top in TOPS:
                with tempfile.NamedTemporaryFile(dir=".", suffix=".json") as f:
                    script = (f"read_verilog -sv replay.v; chparam -set N {N} -set M {m} "
                              f"-set K {k} {top}; synth -top {top} -flatten -lut 4; "
                              f"write_json {Path(f.name).name}")
                    subprocess.run([yosys, "-Qq", "-p", script], check=True)
                    module = json.loads(Path(f.name).read_text())["modules"][top]
                    luts, depth = measure(module, starts, truth[top])
                row = (N, 1 << m, 1 << k, top, luts, depth)
                observed.append(list(map(str, row)))
                print(*row, f"verified {starts} bases", flush=True)
    assert observed == [list(rec.values()) for rec in records], "mapping differs from synthesis.csv"
    print("All 18 networks match the reference outputs and recorded LUT counts and depths.")


if __name__ == "__main__":
    main()
