"""Independent address enumeration, schedule checks, and experiment reproduction."""
import csv
from collections import Counter
from itertools import product
from pathlib import Path
import random

from bank_replay import Planner, fold_columns, schedule


def assert_optimal(seq, mask):
    assert 0 <= mask < 1 << len(seq)
    count = mask.bit_count()
    head = (1 << count) - 1
    assert mask in (head, head << (len(seq) - count))
    first = [bank for i, bank in enumerate(seq) if not (mask >> i) & 1]
    second = [bank for i, bank in enumerate(seq) if (mask >> i) & 1]
    assert len(set(first)) == len(first) == len(set(seq))
    assert len(set(second)) == len(second)


def brute():
    trials = 0
    for b in (1, 2, 4, 8):
        for r, d in product(range(b), repeat=2):
            seq = list(range(r, b)) + [x ^ d for x in range(r)]
            best = []
            for mask in range(1 << b):
                trials += 1
                # Distinct (bank, round) pairs characterize a legal schedule.
                if len({(v, mask >> i & 1) for i, v in enumerate(seq)}) == b:
                    best.append(mask.bit_count())
            choice = schedule(b, r, d)
            assert_optimal(seq, choice.mask(b))
            assert min(best) == choice.count
            assert best.count(choice.count) == 1 << choice.count
    print(f"All masks for widths 1, 2, 4, 8: {trials} trials")


def no_end(seq):
    # Even spending the optimum at *both* ends fails in these cases.
    count = len(seq) - len(set(seq))
    assert max(Counter(seq).values()) == 2
    for head in range(count + 1):
        retained = seq[head:len(seq) - count + head]
        assert len(set(retained)) < len(retained)


def bank_table(columns):
    # Double the address table by toggling one address bit at a time.
    table = [0]
    for column in columns:
        table += [v ^ column for v in table]
    return table


def model_case(columns, m, k):
    planner = Planner(columns, m, k)
    table = bank_table(columns)
    observed = Counter()
    banks = 1 << m
    stride = 1 << k
    for base in range(planner.max_base + 1):
        seq = table[base:base + banks * stride:stride]
        mask = planner.plan(base).mask(banks)
        assert_optimal(seq, mask)
        observed[banks - len(set(seq))] += 1
    assert planner.histogram() == observed
    return planner.max_base + 1


def verify():
    example = Planner([1, 2, 4, 3], 3, 0)
    assert bank_table(example.columns)[5:13] == [5, 6, 7, 3, 2, 1, 0, 7]
    assert example.plan(5).mask(8) == 128
    normalized = 0
    for m in range(1, 8):
        banks = 1 << m
        for delta, offset in product(range(banks), repeat=2):
            seq = list(range(offset, banks)) + [x ^ delta for x in range(offset)]
            assert_optimal(seq, schedule(banks, offset, delta).mask(banks))
            normalized += 1

    legal, bases = 0, 0
    for columns in product(range(4), repeat=5):
        for k in range(4):
            a, b = columns[k:k + 2]
            if not a or not b or a == b:
                try:
                    Planner(columns, 2, k)
                except ValueError:
                    continue
                raise AssertionError("singular hash incorrectly accepted")
            bases += model_case(columns, 2, k)
            legal += 1

    rng = random.Random(20261212)
    random_configs, random_bases = 0, 0
    for m in range(1, 6):
        for k in range(4):
            for _ in range(5):
                columns = [rng.randrange(1 << m) for _ in range(m + k + 3)]
                basis = [1 << i for i in range(m)]
                if m > 1:
                    for _ in range(4 * m):
                        i, j = rng.sample(range(m), 2)
                        basis[i] ^= basis[j]
                rng.shuffle(basis)
                columns[k:k + m] = basis
                random_bases += model_case(columns, m, k)
                random_configs += 1

    # No upper field, and the last valid and first invalid bases.
    for k in range(4):
        p = Planner(fold_columns(3 + k, 3), 3, k)
        assert p.max_base == (1 << k) - 1 and p.histogram() == {0: 1 << k}
        assert p.plan(p.max_base).count == 0
        for base in (-1, p.max_base + 1):
            try:
                p.plan(base)
            except ValueError:
                continue
            raise AssertionError("out-of-range start accepted")
    partial = bank_table([1, 2, 4, 6])[5:11]
    odd_stride = bank_table(fold_columns(5, 2))[8:18:3]
    nonlinear = [0, 1, 2, 3, 3, 0, 1, 2][2:6]
    assert partial == [5, 6, 7, 6, 7, 4] and odd_stride == [2, 1, 1, 0]
    for seq in (partial, odd_stride, nonlinear):
        no_end(seq)
    singular = bank_table([1, 0, 0, 6])[:8]
    assert max(Counter(singular).values()) == 4
    print("Boundary bases and counterexamples verified")
    print(f"Normalized (offset, displacement) cases: {normalized}")
    print(f"All five-bit maps with four banks: {legal} admissible map/stride pairs, {bases} physical starts")
    print(f"Seeded larger maps: {random_configs} map/stride pairs, {random_bases} physical starts")


def experiments(target):
    rows = []
    for m in (3, 4, 5):
        table = bank_table(fold_columns(15, m))
        for k in (0, 1, 2, 3):
            planner = Planner(fold_columns(15, m), m, k)
            counts = planner.histogram()
            width = 1 << m
            total = planner.max_base + 1
            assert sum(counts.values()) == total
            observed = Counter(width - len(set(table[a:a + (width << k):1 << k]))
                               for a in range(total))
            assert observed == counts
            aligned = (1 << (15 - m - k)) << k
            split_total = sum(min(r, width - r) for r in range(width))
            split_total *= (1 << (15 - m - k)) - 1
            split_total <<= k
            rows.append(dict(address_bits=15, banks=width, stride=1 << k, starts=total,
                             end_two_round_starts=total - counts[0], split_two_round_starts=total - aligned,
                             end_deferred=sum(j * n for j, n in counts.items()),
                             split_deferred=split_total, end_worst=max(counts)))
    with target.open(newline="") as f:
        expected = [{key: int(value) for key, value in row.items()} for row in csv.DictReader(f)]
    assert rows == expected
    print(f"Checked {len(rows)} all-start histograms against direct enumeration and summaries")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization")
    brute()
    verify()
    experiments(Path(__file__).with_name("workloads.csv"))
