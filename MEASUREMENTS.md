# What the LUT comparison measures

## Design contract

Each top in [replay.v](replay.v) takes the same 15-bit base word address
and returns one bit per request. A set bit means defer to round two.
Width and stride are compile-time parameters. All three designs use the
same fixed chunk-XOR layout. The legal domain ends at
$2^{15}-1-(B-1)S$. No invalid starts were declared as don't-cares during
synthesis.

* `split_replay` issues the larger aligned piece first. It always gives
  two legal parts, even when the whole vector could issue at once.
* `lane_replay` defers the later hit on each repeated bank. It gets the
  same displacement circuit as the end rule. An incoming slot $x$ waits
  exactly when $x\oplus d\ge r$. This is specialized priority logic,
  much simpler than arbitration over independently supplied addresses.
* `end_replay` uses the highest set bit of that displacement and
  constructs a prefix or suffix. It can defer an earlier hit. A design
  that requires the earliest hit to win cannot freely substitute this rule.

For example, with $B=8$, $r=5$ and $d=6$ the normalized sequence is
`5,6,7,6,7,4,5,2`. Priority defers positions 3, 4 and 6. The end rule
defers positions 0, 1 and 2. Both give two legal rounds and defer the
minimum of three words. Equality of the two masks would be a wrong test.

## Flow and checks

[synth.py](synth.py) starts a fresh Yosys process for each top, for
$m\in\{3,4,5\}$ and $k\in\{0,2\}$. The commands below use placeholders
for the two parameters, the module and the temporary output file.

```text
read_verilog -sv replay.v
chparam -set N 15 -set M <m> -set K <k> <top>
synth -top <top> -flatten -lut 4
write_json <file>
```

The checker counts every mapped `$lut`, ignoring only unconnected
`$scopeinfo` metadata. It checks for at most four inputs, unique drivers
and reachability from the outputs. Primary inputs and constants have
depth zero. A LUT adds one level to its deepest input. The reported
depth is the maximum over all mask bits.

For each legal start the checker folds **the actual address of every
word** into a bank number. It builds the priority mask by tracking
already seen banks, the split mask from the boundary, and the end mask
with the general matrix planner. It requires the two sets of banks
served in their respective rounds to have sizes summing to $B$. For
both optimal policies it also requires the first set to equal the set
of all touched banks. Finally it interprets the LUT truth tables using
packed bit vectors over all legal starts and compares every output bit
against its own reference. This checks the actual mapped logic under
two-valued inputs. It assumes the synthesis front end interprets the
source as intended.

## Results

The full [mapping table](synthesis.csv) has 18 rows. For 32 banks there
are 32,737 valid starts at stride one and 32,644 at stride four. Each
of the three designs was checked at all 65,381 starts across both strides.

| Stride | Split LUT4 | Levels | Priority LUT4 | Levels | End LUT4 | Levels |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 32 | 2 | 95 | 6 | 67 | 8 |
| 4 | 32 | 2 | 96 | 6 | 53 | 6 |

The stride-four difference is $96-53=43$ LUTs, or 44.8% of the
priority count. These numbers depend on the RTL, mapper and tool
build. Neither policy has a proved circuit-size lower bound. LUT
depth ignores wiring and fan-out. The comparison excludes data paths,
grant distribution, state, memory ports and placement.

[workloads.csv](workloads.csv) weights every valid base once. The columns
`end_two_round_starts` and `split_two_round_starts` count requests
with a nonempty second round. The two `deferred` columns count words
summed across requests, and `end_worst` gives the largest individual
deferral. At stride four with 32 banks, the end rule needs a second
round at 21,700 starts and defers 48,128 words. Aligned splitting
needs a second round at 31,620 starts and defers 261,120 words.
Priority matches the end rule on both counts.

## Six read streams with tails

[adi_screen.py](adi_screen.py) generates addresses inspired by the
[PolyBench/C ADI forward sweeps](https://github.com/ferrandi/PolyBenchC/blob/master/stencils/adi/adi.c).
This is a service-round calculation for a subset of reads. It omits
computation, dependencies between requests, writes, caches and timing.

For an $N$ by $N$ row-major array at word zero, let $i,j$ run over
$1,\ldots,N-2$. For each fixed $j$ group consecutive $i$ values in
vectors of up to 32. For each $e\in\{-1,0,1\}$ form separate reads at
$jN+i+e$ and $(i+e)N+j$. Each element occupies one word. Count the
maximum bank occupancy of each request, including the final short
vector. Use the end rule only for full vectors with power-of-two
strides, falling back to ordinary arbitration for the others.

| Side | Requests | Eligible | XOR priority rounds | End with fallback | Padded modulo |
|---:|---:|---:|---:|---:|---:|
| 128 | 3,024 | 2,268 | 4,032 | 4,032 | 3,024 |
| 200 | 8,316 | 3,564 | 15,463 | 15,463 | 8,316 |

[Raw counts by active width](adi_screen.csv) include unpadded modulo
banking. Padding changes the pitch to $N+1$. For both sizes, the new
strides 1 and $N+1$ are coprime to 32, so every request uses distinct
banks under modulo banking. At side 200 this uses 0.5% extra storage.
The example shows why a designer who can change the layout should
also evaluate padding.
