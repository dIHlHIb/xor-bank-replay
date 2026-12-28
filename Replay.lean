import Init

/-!
A minimum one-end replay for a full read. All intervals are half-open.
Positions are numbered from zero in vector order. Natural-number XOR is
bitwise XOR with implicit zero extension.
-/

namespace Replay

private theorem cancel (x d : Nat) : x ^^^ d ^^^ d = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Within the low h+1 bits, XOR with d switches the two halves. -/
private theorem halves {h d x : Nat} (hd : 2^h ≤ d) (hd' : d < 2^(h+1))
    (hx : x < 2^(h+1)) : (x ^^^ d) < 2^h ↔ 2^h ≤ x := by
  have one : d / 2^h = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using hd
    · rw [Nat.pow_succ, Nat.mul_comm] at hd'
      exact hd'
  have two : x / 2^h < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h), Nat.mul_comm]
    simpa [Nat.pow_succ] using hx
  rw [← Nat.one_mul (2^h), ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h),
      Nat.xor_div_two_pow, one, ← Nat.le_div_iff_mul_le (Nat.two_pow_pos h)]
  have cases2 : ∀ n : Nat, n < 2 → n = 0 ∨ n = 1 := by intro n hn; omega
  rcases cases2 _ two with eq | eq <;> rw [eq] <;> decide

/-- XOR preserves block boundaries and reverses the side of the midpoint. -/
private theorem block {h d : Nat} (hd : 2^h ≤ d) (hd' : d < 2^(h+1)) (q x : Nat) :
    let p := 2^(h+1)
    let a := q*p
    ((x ^^^ d) < a ↔ x < a) ∧ ((x ^^^ d) < a+p ↔ x < a+p) ∧
    (a ≤ x → x < a+p → ((x ^^^ d) < a+2^h ↔ a+2^h ≤ x)) := by
  dsimp only
  have bd (j : Nat) : (x ^^^ d) < j*2^(h+1) ↔ x < j*2^(h+1) := by
    rw [← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.xor_div_two_pow,
        Nat.div_eq_of_lt hd', Nat.xor_zero, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  refine ⟨bd q, by simpa [Nat.succ_mul] using bd (q+1), ?_⟩
  intro lo hi
  have eq : x / 2^(h+1) = q := Nat.div_eq_of_lt_le lo (by rwa [Nat.succ_mul])
  have rem (y : Nat) (hy : y / 2^(h+1) = q) :
      y % 2^(h+1) = y - q*2^(h+1) := by rw [Nat.mod_eq_sub_div_mul, hy]
  have eq' : (x ^^^ d) / 2^(h+1) = q := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hd', Nat.xor_zero, eq]
  have sw := halves hd hd' (Nat.mod_lt x (Nat.two_pow_pos _))
  have ident : (x ^^^ d) % 2^(h+1) = (x % 2^(h+1) ^^^ d) := by
    rw [Nat.xor_mod_two_pow, Nat.mod_eq_of_lt hd']
  rw [← ident, rem _ eq, rem _ eq'] at sw
  omega

/-- The quotient by a block's length selects a block contained in [0,B). -/
private theorem fits {r B p : Nat} (hr : r < B) (hp : 0 < p) (dvd : p ∣ B) :
    r / p * p + p ≤ B := by
  obtain ⟨j, rfl⟩ := dvd
  rw [Nat.mul_comm p j] at hr ⊢
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ ((Nat.div_lt_iff_lt_mul hp).mpr hr)

/-- No list of distinct values contained in ys can be longer than ys. -/
private theorem length_bound {xs ys : List Nat} (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp hn
    have mem := hs x (by simp)
    have smaller : xs.length ≤ (ys.erase x).length := by
      apply ih nd
      intro y hy
      have ne : y ≠ x := by intro e; exact fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (hs y (by simp [hy]))
    rw [List.length_erase_of_mem mem] at smaller
    have pos : 0 < ys.length := by
      cases ys with
      | nil => simp at mem
      | cons => simp
    simp only [List.length_cons]
    omega

/-- First round [l,u), second round its complement in [0,B).
    The last clause quantifies over arbitrary, possibly scattered first rounds. -/
structure Optimal (f : Nat → Nat) (B l u count : Nat) : Prop where
  bounds : l ≤ u ∧ u ≤ B
  oneEnd : l = 0 ∨ u = B
  size : (u - l) + count = B
  separate : ∀ i j, i < j → j < B → f i = f j → ((l ≤ i ∧ i < u) ↔ ¬(l ≤ j ∧ j < u))
  cover : ∀ i, i < B → ∃ j, l ≤ j ∧ j < u ∧ f j = f i
  minimum : ∀ xs : List Nat, (∀ i ∈ xs, i < B) → (xs.map f).Nodup → xs.length + count ≤ B

private theorem certify {f : Nat → Nat} {B l u count : Nat}
    (bounds : l ≤ u ∧ u ≤ B) (oneEnd : l = 0 ∨ u = B) (size : (u-l) + count = B)
    (sep : ∀ i j, i < j → j < B → f i = f j → ((l ≤ i ∧ i < u) ↔ ¬(l ≤ j ∧ j < u)))
    (cov : ∀ i, i < B → ∃ j, l ≤ j ∧ j < u ∧ f j = f i) :
    Optimal f B l u count := by
  refine ⟨bounds, oneEnd, size, sep, cov, ?_⟩
  intro xs valid nd
  have le : (xs.map f).length ≤ ((List.range' l (u-l)).map f).length := by
    apply length_bound nd
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, hj, hj', eq⟩ := cov i (valid i hi)
    refine List.mem_map.mpr ⟨j, List.mem_range'.mpr ⟨j-l, by omega, ?_⟩, eq⟩
    simp only [Nat.one_mul]
    omega
  simp only [List.length_map, List.length_range'] at le
  omega

/-- Normalized bank numbers in vector order. -/
def bank (B r d i : Nat) := if r+i < B then r+i else (r+i-B) ^^^ d

private theorem collide {B r d i j : Nat} (lt : i < j) :
    bank B r d i = bank B r d j ↔ r+i < B ∧ B ≤ r+j ∧ r+i = ((r+j-B) ^^^ d) := by
  unfold bank
  split <;> split
  · omega
  · omega
  · omega
  · rename_i hi hj
    constructor
    · intro eq
      have same := congrArg (· ^^^ d) eq
      simp only [cancel] at same
      omega
    · omega

/-- If precisely the last c incoming slots have partners, defer those slots. -/
private theorem tailCase {m r d c : Nat} (hr : r < 2^m) (hd : d < 2^m) (hc : c ≤ r)
    (cross : ∀ x, x < r → (r ≤ x ^^^ d ↔ r ≤ x+c)) :
    Optimal (bank (2^m) r d) (2^m) 0 (2^m-c) c := by
  apply certify (by omega) (by omega) (by omega)
  · intro i j lt hj eq
    obtain ⟨hi, hj', same⟩ := (collide lt).mp eq
    have := (cross (r+j-2^m) (by omega)).mp (by omega)
    omega
  · intro j hj
    by_cases hj' : j < 2^m-c
    · exact ⟨j, by omega, hj', rfl⟩
    let x := r+j-2^m
    have hx : x < r := by unfold x; omega
    have lo : r ≤ x ^^^ d := (cross x hx).mpr (by unfold x; omega)
    have hi := Nat.xor_lt_two_pow (Nat.lt_trans hx hr) hd
    have pos : 2^m ≤ r+j := by omega
    refine ⟨(x ^^^ d)-r, by omega, by omega, (collide (by omega)).mpr ?_⟩
    change _ ∧ _ ∧ _ = x ^^^ d
    omega

/-- If precisely the first c old slots have partners, defer those slots. -/
private theorem headCase {m r d c : Nat} (hr : r < 2^m) (hc : r+c ≤ 2^m)
    (cross : ∀ y, r ≤ y → (y ^^^ d < r ↔ y < r+c)) :
    Optimal (bank (2^m) r d) (2^m) c (2^m) c := by
  apply certify (by omega) (by omega) (by omega)
  · intro i j lt hj eq
    obtain ⟨hi, hj', same⟩ := (collide lt).mp eq
    have eq' : (r+i) ^^^ d = r+j-2^m := by rw [same, cancel]
    have := (cross (r+i) (by omega)).mp (by omega)
    omega
  · intro i hi
    by_cases hi' : c ≤ i
    · exact ⟨i, hi', hi, rfl⟩
    let x := (r+i) ^^^ d
    have hx : x < r := (cross (r+i) (by omega)).mpr (by omega)
    refine ⟨2^m-r+x, by omega, by omega, Eq.symm ((collide (by omega)).mpr ?_)⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [show r+(2^m-r+x)-2^m = x by omega]
    exact (cancel (r+i) d).symm

/-- The least power of two strictly greater than d, with period 1 at zero. -/
def period (d : Nat) := if d = 0 then 1 else 2^(d.log2+1)

theorem period_spec (d : Nat) : (∃ j : Nat, period d = 2^j) ∧ d < period d ∧
    ∀ j : Nat, d < 2^j → period d ≤ 2^j := by
  by_cases zero : d = 0
  · subst d
    exact ⟨⟨0, rfl⟩, by decide, fun j _ => Nat.two_pow_pos j⟩
  · rw [period, if_neg zero]
    exact ⟨⟨_, rfl⟩, Nat.lt_log2_self, fun _ hj =>
      Nat.pow_le_pow_right (by decide) ((Nat.log2_lt zero).mpr hj)⟩

/-- Defer a suffix below the midpoint, a prefix at or above the midpoint. -/
def Scheduled (f : Nat → Nat) (B r d : Nat) : Prop :=
  let p := period d
  let t := r % p
  let c := min t (p-t)
  Optimal f B (if t < p-t then 0 else c) (if t < p-t then B-c else B) c

theorem normalized {m r d : Nat} (hr : r < 2^m) (hd : d < 2^m) :
    Scheduled (bank (2^m) r d) (2^m) r d := by
  by_cases zero : d = 0
  · subst d
    simp [Scheduled, period, Nat.mod_one]
    apply tailCase hr (Nat.two_pow_pos _) (Nat.zero_le r)
    intro x _
    simp
  let h := d.log2
  let p := 2^(h+1)
  let t := r % p
  let a := r / p * p
  have hp : 0 < p := Nat.two_pow_pos _
  have upper : d < p := Nat.lt_log2_self
  have H : p = 2^h * 2 := Nat.pow_succ _ _
  have rem : t = r - a := Nat.mod_eq_sub_div_mul
  have low : a ≤ r := Nat.div_mul_le_self _ _
  have small : t < p := Nat.mod_lt _ hp
  have high : a+p ≤ 2^m :=
    fits hr hp (Nat.pow_dvd_pow 2 ((Nat.log2_lt zero).mpr hd))
  have blocks := block (Nat.log2_self_le zero) upper (r/p)
  unfold Scheduled period
  rw [if_neg zero]
  change Optimal _ _ (if t < p-t then 0 else min t (p-t))
    (if t < p-t then 2^m-min t (p-t) else 2^m) (min t (p-t))
  by_cases left : t < p-t
  · rw [if_pos left, if_pos left, Nat.min_eq_left (by omega)]
    apply tailCase hr hd (by omega)
    intro x hx
    obtain ⟨below, _, swap⟩ := blocks x
    change (x ^^^ d < a ↔ x < a) at below
    by_cases outside : x < a
    · omega
    have mid : (x ^^^ d < a + 2^h ↔ a + 2^h ≤ x) :=
      swap (by change a ≤ x; omega) (by change x < a+p; omega)
    omega
  · rw [if_neg left, if_neg left, Nat.min_eq_right (by omega)]
    apply headCase hr (by omega)
    intro y hy
    obtain ⟨_, above, swap⟩ := blocks y
    change (y ^^^ d < a+p ↔ y < a+p) at above
    by_cases outside : a+p ≤ y
    · omega
    have mid : (y ^^^ d < a + 2^h ↔ a + 2^h ≤ y) :=
      swap (by change a ≤ y; omega) (by change y < a+p; omega)
    omega

private theorem transport {f g : Nat → Nat} {B l u c : Nat}
    (opt : Optimal f B l u c)
    (same : ∀ i j, i < B → j < B → (g i = g j ↔ f i = f j)) :
    Optimal g B l u c := by
  apply certify opt.bounds opt.oneEnd opt.size
  · intro i j lt hj eq
    exact opt.separate i j lt hj ((same i j (Nat.lt_trans lt hj) hj).mp eq)
  · intro i hi
    obtain ⟨j, low, high, eq⟩ := opt.cover i hi
    exact ⟨j, low, high, (same j i (Nat.lt_of_lt_of_le high opt.bounds.2) hi).mpr eq⟩

private theorem bank_lt {m r d i : Nat} (hr : r < 2^m) (hd : d < 2^m)
    (hi : i < 2^m) : bank (2^m) r d i < 2^m := by
  unfold bank
  split
  · assumption
  · exact Nat.xor_lt_two_pow (by omega) hd

/-- Concatenating an arbitrary high field and a bounded low field. -/
private theorem joinBits (a : Nat) {i b : Nat} (hb : b < 2^i) :
    2^i * a + b = (2^i * a) ^^^ b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_two_pow_mul_add a hb, Nat.testBit_xor, Nat.testBit_two_pow_mul]
  by_cases h : j < i
  · simp [h, Nat.not_le.mpr h]
  · have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))
    simp [h, Nat.le_of_not_lt h, off]

/-- Natural numbers encode finite bit strings. A finite address map can be
    extended by ignoring high bits. invert is the inverse on the slot field. -/
structure Hash (m k : Nat) where
  H : Nat → Nat
  bounded : ∀ x, H x < 2^m
  linear : ∀ x y, H (x ^^^ y) = H x ^^^ H y
  invert : Nat → Nat
  invBound : ∀ y, y < 2^m → invert y < 2^m
  left : ∀ x, x < 2^m → invert (H (2^k * x)) = x
  right : ∀ y, y < 2^m → H (2^k * invert y) = y

namespace Hash
variable {m k : Nat} (F : Hash m k)

def high (q : Nat) := F.H (2^k * (2^m * q))

def delta (q : Nat) := F.invert (F.high q ^^^ F.high (q+1))

theorem delta_lt (q : Nat) : F.delta q < 2^m :=
  F.invBound _ (Nat.xor_lt_two_pow (F.bounded _) (F.bounded _))

private theorem slotXor (x y : Nat) :
    F.H (2^k * (x ^^^ y)) = F.H (2^k * x) ^^^ F.H (2^k * y) := by
  have e : 2^k * (x ^^^ y) = (2^k * x) ^^^ (2^k * y) := by
    simpa only [Nat.shiftLeft_eq, Nat.mul_comm _ (2^k)] using
      (Nat.shiftLeft_xor_distrib (a := x) (b := y) (i := k))
  rw [e, F.linear]

def label (q u x : Nat) := (F.H (2^k*x) ^^^ F.high q) ^^^ F.H u

private theorem atSlot (q : Nat) {u x : Nat} (hu : u < 2^k) (hx : x < 2^m) :
    F.H (2^k * (2^m*q+x) + u) = F.label q u x := by
  rw [joinBits _ hu, F.linear, joinBits _ hx, F.slotXor,
      Nat.xor_comm _ (F.H (2^k * x))]
  rfl

private theorem next (q u x : Nat) :
    F.label q u (x ^^^ F.delta q) = F.label (q+1) u x := by
  have e : F.H (2^k * F.delta q) = F.high q ^^^ F.high (q+1) :=
    F.right _ (Nat.xor_lt_two_pow (F.bounded _) (F.bounded _))
  unfold label
  rw [F.slotXor, e, Nat.xor_comm (F.high q) (F.high (q+1)),
      ← Nat.xor_assoc, Nat.xor_assoc _ (F.high q) (F.high q), Nat.xor_self, Nat.xor_zero]

private theorem labelInj (q u : Nat) {x y : Nat} (hx : x < 2^m) (hy : y < 2^m)
    (eq : F.label q u x = F.label q u y) : x = y := by
  have e := congrArg (fun z => F.invert (z ^^^ F.H u ^^^ F.high q)) eq
  simpa only [label, cancel, F.left _ hx, F.left _ hy] using e

/-- Base split into the block, slot and low residue. -/
private theorem relabel {a q r u i : Nat}
    (splitBase : a = 2^k * (2^m*q + r) + u)
    (hr : r < 2^m) (hu : u < 2^k) (hi : i < 2^m) :
    F.H (a + 2^k*i) = F.label q u (bank (2^m) r (F.delta q) i) := by
  have step : a + 2^k*i = 2^k * (2^m*q + (r+i)) + u := by
    rw [splitBase, ← Nat.add_assoc (2^m*q) r i, Nat.mul_add _ (2^m*q+r) i]
    exact Nat.add_right_comm _ _ _
  rw [step]
  unfold bank
  split
  · exact F.atSlot _ hu (by assumption)
  · have e : 2^m*q + (r+i) = 2^m*(q+1) + (r+i-2^m) := by
      rw [Nat.mul_succ]
      omega
    rw [e, F.next]
    exact F.atSlot _ hu (by omega)

/-- Full word-address theorem. Finite memories use the restriction to bases
    with a valid last address. High bits past the address width may be ignored. -/
theorem physical (a : Nat) :
    Scheduled (fun i => F.H (a + 2^k*i)) (2^m) (a / 2^k % 2^m)
      (F.delta (a / 2^k / 2^m)) := by
  let q := a / 2^k / 2^m
  let r := a / 2^k % 2^m
  let u := a % 2^k
  have splitBase : a = 2^k * (2^m*q + r) + u := by
    unfold q r u
    rw [Nat.div_add_mod, Nat.div_add_mod]
  have hr : r < 2^m := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hu : u < 2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hd := F.delta_lt q
  apply transport (normalized hr hd)
  intro i j hi hj
  dsimp only
  rw [F.relabel splitBase hr hu hi, F.relabel splitBase hr hu hj]
  exact ⟨F.labelInj q u (bank_lt hr hd hi) (bank_lt hr hd hj), congrArg (F.label q u)⟩

end Hash
end Replay

#print axioms Replay.normalized
#print axioms Replay.period_spec
#print axioms Replay.Hash.physical
