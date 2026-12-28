# Why one end suffices

## Model and reduction

Each bank can return one word per service round. Each request needs
one distinct word. We may choose any subset for the first round and want
as few outstanding requests as possible after it. We number requests in
increasing address order, independently of their issue round.

Let the address width be $n$, the number of banks $B=2^m$, and the
word stride $S=2^k$, with $m\ge1$, $k\ge0$ and $m+k\le n$. Require
$0\le a$ and $a+(B-1)S<2^n$. There is no wraparound.
View an integer as its binary vector when applying the bank map $H$.
This map takes $n$ bits to $m$ bits and preserves XOR, denoted $\oplus$.
The columns numbered $k,\ldots,k+m-1$ must be independent. They form
the square matrix of $L(x)=H(Sx)$ for $0\le x<B$. Independence is
equivalent to invertibility, since a kernel vector gives a dependence
and a one-to-one map between these two equal finite spaces is onto.

Write $a=S(Bq+r)+u$, $0\le u<S$, $0\le r<B$. Within a block, $q$ and
$u$ are fixed and the slot $x$ ranges from 0 through $B-1$. Concatenating
these disjoint fields is the same as XORing their contributions. Thus

$$
H(S(Bq+x)+u)=H(SBq)\oplus L(x)\oplus H(u).
$$

Each aligned block therefore uses every bank exactly once.
For $r=0$ we finish in one round. Otherwise the first $B-r$ requests
come from block $q$ and the last $r$ from block $q+1$. XOR all bank
numbers with $H(SBq)\oplus H(u)$ and apply $L^{-1}$. These are bijections,
so they preserve which requests conflict. With

$$
d=L^{-1}\big(H(SBq)\oplus H(SB(q+1))\big)
$$

the bank sequence becomes

```text
old block                       incoming block
r, r+1, ..., B-1       |        0 XOR d, 1 XOR d, ..., (r-1) XOR d
```

In particular, there is at most one hit in each part on any bank.
If $d=0$ the sequence is a cyclic shift, so the formula with $P=1$
gives the correct answer zero.

## The crossing pairs

Assume $d>0$. Let $P$ be the smallest power of two exceeding $d$,
$h=P/2$, $t=r\bmod P$, and $b=r-t$. Thus $h\le d<P$ and $P$ divides $B$.
The involution $T(x)=x\oplus d$ leaves each aligned interval of length
$P$ invariant. It changes the bit of weight $h$, exchanging the two
halves. All higher bits are untouched.

A repeated bank corresponds to a pair $x<r\le y$ with $y=T(x)$.
Both slots must lie in $[b,b+P)$, since all other intervals lie on
one side of the cut. The two cases below identify an entire side of
the pairs without computing their individual partners.

| Position of the cut | Slots that have partners across the cut | Deferred request positions |
|---|---|---|
| $t<h$ | Incoming $x\in[b,r)$, all mapped into $[b+h,b+P)$ | $[B-t,B)$ |
| $t\ge h$ | Old $y\in[r,b+P)$, all mapped back into $[b,b+h)$ | $[0,P-t)$ |

In the first row every indicated incoming slot has a partner because
$b+h>r$. Earlier incoming slots lie in lower intervals and cannot have
one. Incoming slot $x$ is request $B-r+x$, so these are the final $t$
requests. In the second row $b+h\le r$. Every indicated old slot
has a partner, and all later old slots lie in higher intervals.
Old slot $y$ is request $y-r$, giving the first $P-t$ requests.
At $t=h$ either end works. At $t=0$ the first row is empty.

There are exactly $c=\min(t,P-t)$ repeated banks. Their two-hit pairs
are disjoint. Removing one member of every pair leaves a first round
with one request per touched bank, and the chosen members lie within a
single block, so the second round is conflict-free too. Conversely, a
legal first round must leave at least one request per pair. Hence $c$
is the minimum even if the controller may defer a scattered subset.
In fact there are $2^c$ optimal masks, one independent binary choice
per pair. If $c>0$ a second round is necessary.

## From the formula to logic

For $w=n-m-k$ upper bits, write $C_j$ for column $m+k+j$ of $H$.
If $q$ has $s$ trailing ones and a successor in range, incrementing
it toggles exactly bits $0$ through $s$. Consequently

$$
d=\bigoplus_{j=0}^{s} L^{-1}(C_j).
$$

[The planner](bank_replay.py) inverts the slot matrix by binary
elimination and precomputes these cumulative XORs. The final block
allows only $r=0$, so no lookup is needed there. For a histogram over
all valid bases, there are $2^{w-s-1}$ upper fields with exactly $s$
trailing ones for $0\le s<w$. Each permits all $B$ offsets and $S$
low residues. The final block contributes $S$ zeros. This accounts for
$S((2^w-1)B+1)=2^n-(B-1)S$ bases, including the case $w=0$.

[The RTL](replay.v) uses the XOR of consecutive $m$-bit chunks.
Address bit $j$ contributes the bank bit of weight $2^{j\bmod m}$.
The slot matrix rotates by $k\bmod m$. Its inverse cancels the same
rotation on the high-field columns, so high bit $j$ of $q$ contributes
slot bit $j\bmod m$ to $d$. This explains why the displacement circuit
can fold the carry bits starting at bit zero even at stride four.

The OR of the bits of $d$ at and above each bit position builds
$P-1$. XORing this mask with its right shift isolates the bit of weight
$P/2$ when $d>0$. If this bit of $r$ is clear, take the suffix of length
$r$ masked by $P-1$. Otherwise take the prefix of length $(-r)\bmod P$,
which equals $P-t$ in this branch. When $d=0$ the mask is zero.
The all-ones final upper field cannot cause a spurious deferral since
a valid base there has $r=0$.

## Where the argument breaks

All four examples below are tested in [check_model.py](check_model.py).
Matrix columns are listed from low bit to high bit.

* **Short read.** With eight banks, columns `[1,2,4,6]`, base 5 and
  stride 1, the first six positions hit `5,6,7,6,7,4`. Deferring two
  requests suffices, but every contiguous four-position remainder has
  a duplicate. Even dividing the two deferrals between both ends fails.
* **Other stride.** With four banks, columns `[1,2,1,2,1]`, base 8
  and stride 3, the hits are `2,1,1,0`. One of the middle two must wait
  to attain the minimum of one.
* **Arbitrary block permutations.** Let consecutive blocks visit
  `0,1,2,3` and `3,0,1,2`. Base 2 at unit stride gives `2,3,3,0`.
  Each block is a permutation and the full read hits each bank at most
  twice. Neither end contains a member of the sole pair.
* **Singular slot map.** With eight banks, columns `[1,0,0,6]` and
  base 0 at unit stride, the first eight addresses alternate between
  banks 0 and 1. Four rounds are necessary.

## Formal correspondence

[Replay.lean](Replay.lean) uses a natural number for a binary word.
Extend a finite map by ignoring bits above its input width. This preserves
XOR and makes the unused successor of the last block harmless.
`Hash` states boundedness, XOR linearity and both inverse laws on the
slot field. `Hash.relabel` expresses the physical hit as a relabelled
normalized hit. `Hash.physical` transports the schedule through this
injection for every base, hence for all physically valid bases.

`period_spec` proves minimality of $P$. The lemmas `halves` and `block`
use natural-number XOR, division and remainder. `normalized` applies
the two cases to the sequence `bank`. In `Optimal`, $[l,u)$ is the
first round. The fields record bounds, the end condition, size,
separation of every equal-bank pair, coverage and a universal length
bound for first rounds. For the bound, `certify` embeds the distinct
bank values of an arbitrary first round in the list of banks served
by the constructed interval. The count of optimal masks, carry
implementation, finite histogram and circuit measurements are outside
the formal statement.
