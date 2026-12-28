"""Exact two-round schedules for unaligned full-width XOR-banked reads."""

from collections import Counter
from dataclasses import dataclass


def linear(columns, word):
    """Apply a GF(2) matrix stored as integer columns, low bit first."""
    if word < 0 or word.bit_length() > len(columns):
        raise ValueError("input outside the matrix domain")
    value = 0
    while word:
        bit = word & -word
        value ^= columns[bit.bit_length() - 1]
        word ^= bit
    return value


def inverse_columns(basis):
    """Return the inverse of a square GF(2) matrix."""
    width = len(basis)
    if any(v < 0 or v.bit_length() > width for v in basis):
        raise ValueError("basis column outside the bank range")
    pivots = {}
    for j, vector in enumerate(basis):
        value, tag = vector, 1 << j
        while value:
            i = value.bit_length() - 1
            if i not in pivots:
                pivots[i] = value, tag
                break
            row, label = pivots[i]
            value, tag = value ^ row, tag ^ label
        else:
            raise ValueError("aligned lane map is singular for this stride")
    inverse = []
    for j in range(width):
        value, tag = 1 << j, 0
        while value:
            row, label = pivots[value.bit_length() - 1]
            value, tag = value ^ row, tag ^ label
        inverse.append(tag)
    return inverse


@dataclass(frozen=True)
class Replay:
    end: str
    count: int

    def mask(self, banks):
        low_mask = (1 << self.count) - 1
        return low_mask << (banks - self.count) if self.end == "tail" else low_mask


def schedule(banks, offset, delta):
    """delta is the next block's bank displacement in *lane* coordinates."""
    if banks <= 0 or banks & (banks - 1) or not (0 <= offset < banks and 0 <= delta < banks):
        raise ValueError("expected a power of two and two in-range slots")
    if delta == 0:
        return Replay("none", 0)
    period = 1 << delta.bit_length()
    position = offset % period
    if position == 0:
        return Replay("none", 0)
    if position < period // 2:
        return Replay("tail", position)
    return Replay("head", period - position)


class Planner:
    """For a fixed hash, word-address width and power-of-two stride."""

    def __init__(self, columns, bank_bits, stride_log2):
        self.columns = tuple(columns)
        self.n = len(self.columns)
        self.k = stride_log2
        if bank_bits < 1 or self.k < 0 or bank_bits + self.k > self.n:
            raise ValueError("a full group must fit in the address space")
        self.banks = 1 << bank_bits
        if any(not 0 <= col < self.banks for col in self.columns):
            raise ValueError("invalid bank column")
        self.block_shift = bank_bits + self.k
        self.max_base = (1 << self.n) - 1 - ((self.banks - 1) << self.k)
        inverse = inverse_columns(self.columns[self.k:self.block_shift])
        delta = 0
        self.deltas = []
        for column in self.columns[self.block_shift:]:
            delta ^= linear(inverse, column)
            self.deltas.append(delta)

    def plan(self, base):
        if not 0 <= base <= self.max_base:
            raise ValueError("vector crosses end of physical address space")
        offset = (base >> self.k) % self.banks
        if offset == 0:
            return Replay("none", 0)
        block = base >> self.block_shift
        carry = ((block + 1) & -(block + 1)).bit_length() - 1
        return schedule(self.banks, offset, self.deltas[carry])

    def histogram(self):
        """Exact #valid physical bases with j deferred lanes, all bases equally weighted."""
        low_residues = 1 << self.k
        counts = Counter({0: low_residues})  # Last block admits only offset zero.
        for trailing, delta in enumerate(self.deltas):
            blocks = 1 << (len(self.deltas) - trailing - 1)
            for offset in range(self.banks):
                counts[schedule(self.banks, offset, delta).count] += blocks * low_residues
        return dict(sorted(counts.items()))


def fold_columns(width, bank_bits):
    return [1 << (i % bank_bits) for i in range(width)]
