"""Generate six neighbour streams inspired by the PolyBench/C ADI sweeps.

Group independent i systems into vectors; each element occupies one bank word.
No cache, broadcasts, computation, or timing model; each distinct word of a bank
uses one port. Count full and short vectors (including the tail) separately.
"""
import csv
from collections import Counter, defaultdict
from pathlib import Path
from bank_replay import Planner, fold_columns


def measure(size):
    banks = 32
    n = (size * size - 1).bit_length()
    columns = fold_columns(n, 5)
    xor_bank = [0]
    for column in columns:
        xor_bank += [bank ^ column for bank in xor_bank]
    planners = {1: Planner(columns, 5, 0)}
    if size & (size - 1) == 0:
        planners[size] = Planner(columns, 5, size.bit_length() - 1)
    rows = defaultdict(Counter)
    for i in range(1, size - 1, banks):
        lanes = min(banks, size - 1 - i)
        row = rows[lanes]
        for j in range(1, size - 1):
            for offset in (-1, 0, 1):
                for along_row in (True, False):
                    if along_row:
                        addr, stride = j * size + i + offset, 1
                        padded, padded_stride = j * (size+1) + i + offset, 1
                    else:
                        addr, stride = (i + offset) * size + j, size
                        padded, padded_stride = (i + offset) * (size+1) + j, size+1
                    words = [addr + l * stride for l in range(lanes)]
                    folded = Counter(xor_bank[a] for a in words)
                    padded_banks = Counter((padded + l * padded_stride) % banks for l in range(lanes))
                    assert max(padded_banks.values()) == 1
                    row["requests"] += 1
                    row["modulo_rounds"] += max(Counter(a % banks for a in words).values())
                    row["padded_modulo_rounds"] += max(padded_banks.values())
                    row["folded_arbiter_rounds"] += max(folded.values())
                    if lanes == banks and stride in planners:
                        mask = planners[stride].plan(addr)
                        assert mask.count == lanes - len(folded)
                        row["end_eligible"] += 1
                        row["end_or_arbiter_rounds"] += 1 + bool(mask.count)
                    else:
                        row["end_or_arbiter_rounds"] += max(folded.values())
    return [dict(size=size, lanes=lanes, end_eligible=0) | dict(items)
            for lanes, items in rows.items()]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization")
    stats = measure(128) + measure(200)
    with Path(__file__).with_name("adi_screen.csv").open(newline="") as f:
        expected = [{key: int(v) for key, v in row.items()} for row in csv.DictReader(f)]
    assert stats == expected
    for size in (128, 200):
        total = Counter()
        for row in stats:
            if row["size"] == size:
                total.update(row)
        print(f"Side {size}, {total['requests']} requests, {total['end_eligible']} eligible, "
              f"rounds with priority / end+fallback / padded modulo = "
              f"{total['folded_arbiter_rounds']} / {total['end_or_arbiter_rounds']} / "
              f"{total['padded_modulo_rounds']}")
