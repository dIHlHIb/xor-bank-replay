# Minimum one-end replay for XOR-banked vector reads

**dIHlHIb** · MIT · AI-made and not reviewed by a human.

A vector memory controller can issue a maximum number of words in the first
round and describe the entire second round with **one end and one length**.
This applies to full-width reads at a power-of-two stride under a fixed XOR
bank map that sends each aligned block of requests to distinct banks. Starts
may be unaligned. It lets a specialized controller compute the replay mask
from the base address without comparing every request with its possible partner.

For example, eight requests can hit banks in this order.

```text
position    0 1 2 3 4 5 6 7
bank        5 6 7 3 2 1 0 7
round       1 1 1 1 1 1 1 2
```

The address block boundary is after position 2. Splitting there would
defer at least three words. Only bank 7 repeats, so deferring just the
last word is optimal.

## Exact statement

Use word addresses and number bits from the least significant end. Write
$B=2^m$, $S=2^k$ and $a=S(Bq+r)+u$ with $0\le r<B$ and $0\le u<S$.
For the binary-linear bank map $H$, let $L(x)=H(Sx)$ on $m$-bit slots.
Define the displacement in **slot coordinates** by

$$
d=L^{-1}\big(H(SBq)\oplus H(SB(q+1))\big).
$$

If $r=0$, the second block is unused and one can take $d=0$.
Let $P$ be the least power of two strictly greater than $d$,
$t=r\bmod P$ and $c=\min(t,P-t)$.

**Theorem.** For $B$ single-port banks and a full read of the $B$ valid,
distinct words $a+iS$ ($0\le i<B$) with $L$ invertible, deferring the last
$c$ requests if $2t<P$ and the first $c$ otherwise gives two conflict-free
rounds, the first serving every touched bank exactly once, and no legal
first round can leave fewer than $c$ requests.

Skip an empty second round. In the example, the bank columns in low-bit
order are `[1, 2, 4, 3]`, $a=5$, $S=1$, $d=3$, $P=4$ and $t=1$.
See the [proof and counterexamples](PROOF.md) for the role of the highest
set bit of $d$ and the derivation of the controller.

In Python, bit zero of the returned mask corresponds to the first request.

```python
from bank_replay import Planner

planner = Planner([1, 2, 4, 3], bank_bits=3, stride_log2=0)
assert planner.plan(5).mask(8) == 0b10000000
```

## What is new relative to earlier work

* McAuliffe et al., [US 5,111,389 (1992), condition (A) and the following
  paragraph](https://patents.google.com/patent/US5111389A/en), already give
  the consecutive-column rank test and the two-hit bound via two cosets.
  Here only the columns for the chosen stride must be independent.
* Nootaert, Vandierendonck and De Bosschere study [base-address effects
  and symmetries in XOR conflict counts](https://www.researchgate.net/publication/215749295_How_patterns_in_memory_references_affect_the_performance_of_hash_functions_in_cache_memories)
  in their 2005 technical report, §5. Valero, Peiron and Ayguadé study
  [reordering vector streams in multi-module memories](https://upcommons.upc.edu/server/api/core/bitstreams/45a80bdf-c914-4760-905c-74aa3a948681/content).
* The [Vortex local-memory engine](https://github.com/vortexgpgpu/vortex/blob/master/hw/rtl/mem/VX_lmem_engine.sv)
  illustrates general per-bank selection and replay, including shared-word reads.

The contribution claimed here is the **exact minimum and a contiguous
one-end mask attaining it** for a fixed map. I found no such rule in the
sources checked. This search cannot establish priority.

## Check in one command

From the repository root with Lean **4.19.0**, Python **3.10+** and
native Yosys with `yosys-abc` on the path, run

```sh
sh check.sh
```

The check is offline, serial and uses the Python standard library and Lean
`Init` only. It writes temporary netlists in the current directory. For the
recorded counts use Yosys **0.72+post** at `ce77108c5df1b0fb4cbe2edbc2953d702f792bff`
with its ABC (1.01). Other builds can produce different mappings and fail
the final CSV comparison. The proof alone runs with `lean -j1 Replay.lean`.

* [Replay.lean](Replay.lean) proves the normalized result,
  the least-power specification and `Replay.Hash.physical` for actual
  word addresses. It assumes a bounded XOR-linear map with an inverse
  on the slot field. It proves separation, coverage and the lower bound
  against arbitrary first-round lists with distinct banks. The file prints
  the axiom dependencies. There are no proof holes, added axioms or native
  decision procedures.
* [bank_replay.py](bank_replay.py) constructs a planner from matrix columns.
  [check_model.py](check_model.py) checks it against direct enumeration,
  tries all masks through eight banks and verifies [workloads.csv](workloads.csv).
  The rank equivalence, carry table and histogram derivation are explained
  by hand. The implementation and measurements are checked computationally.
* [synth.py](synth.py) maps [replay.v](replay.v), evaluates the mapped
  truth tables at **every valid base** for each configuration and checks
  [synthesis.csv](synthesis.csv). [Measurements](MEASUREMENTS.md) gives
  the tests, scope and [six-stream example](adi_screen.csv).

## Controller cost and limits

For 15-bit word addresses, 32 banks and the XOR of five-bit chunks,
the measured combinational costs are as follows. Each entry is LUT4 count
and longest LUT path in levels.

| Word stride | Aligned split | Per-lane priority | Minimum one-end |
|---:|---:|---:|---:|
| 1 | 32 / 2 | 95 / 6 | 67 / 8 |
| 4 | 32 / 2 | 96 / 6 | 53 / 6 |

At stride four the end rule saves 43 LUTs against this specific optimal
priority circuit at equal depth. At stride one it costs two extra levels.
The cheaper aligned split can waste a round or defer extra words. The two
optimal policies have identical service-round and deferral counts.

These are mask generators. Routing, data movement, buffers and physical
timing are outside the measurement. The theorem assumes one whole bank
word per request, independent service of distinct banks and free choice
of request order. Short vectors, masks, other strides and arbitrary
permutations between blocks can invalidate the rule. A general controller
needs a fallback.
