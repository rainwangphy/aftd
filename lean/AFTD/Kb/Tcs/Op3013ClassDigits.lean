import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013CubicBandStart

/-!
# op_3013_class_digits

Topic: automata   Node: 3755e90c0a18

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Variable-base encoding for the linear cubic starting lattice in sharing.md.

For d,m there is a common 300-digit encoding of natural labels. For each r between 1 and d−1 with b=floor(log₂(d−r)) in [48,m], all digits are at most floor(b/2). The first is exactly floor(b/2), and every other digit is also at most m−b+2. Every label agreeing on all digits has the same band tag and the same relative bucket at depth 2(floor(log₂(min(b,m−b)+1))+1).
-/

namespace GateWidth.Thin.Radix

set_option maxHeartbeats 1500000

def depth (m b : ℕ) := 2*(Nat.log 2 (min b (m-b)+1)+1)

def baseSize (m b : ℕ) := min (b/2+1) (m-b+3)

lemma capacity (m b : ℕ) (large : 48 ≤ b) :
    2^(53+24*depth m b) ≤ (baseSize m b)^297 := by
  let B := baseSize m b
  let N := min b (m-b)+1
  let l := Nat.log 2 N
  have bp : 2 ≤ B := by unfold B baseSize; omega
  have low : 2^l ≤ N := Nat.pow_log_le_self 2 (by unfold N; omega)
  have bound : N ≤ 2*B := by unfold N B baseSize; omega
  have one : 2^l ≤ B^2 := by
    rw [pow_two]
    exact (low.trans bound).trans (Nat.mul_le_mul_right B bp)
  have e : 53+24*depth m b = 101+l*48 := by unfold depth l N; omega
  change 2^(53+24*depth m b) ≤ B^297
  rw [e,pow_add,pow_mul]
  calc
    2^101*(2^l)^48 ≤ B^101*(B^2)^48 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left bp 101) (Nat.pow_le_pow_left one 48)
    _ = B^(101+2*48) := by rw [pow_add,pow_mul]
    _ ≤ B^297 := Nat.pow_le_pow_right (by omega) (by decide)

def digit (B i x : ℕ) := (x/B^i)%B

lemma digit_succ (B i x : ℕ) : digit B (i+1) x = digit B i (x/B) := by
  unfold digit
  rw [pow_succ',Nat.div_div_eq_div_mul]

lemma digits_injective (B L x y : ℕ) (bp : 0 < B) (hx : x < B^L) (hy : y < B^L)
    (same : ∀ i < L, digit B i x = digit B i y) : x=y := by
  induction L generalizing x y with
  | zero =>
    rw [pow_zero] at hx hy
    omega
  | succ L ih =>
    have units := same 0 (Nat.succ_pos L)
    simp only [digit,pow_zero,Nat.div_one] at units
    rw [pow_succ] at hx hy
    have high : x/B=y/B := by
      apply ih (x:=x/B) (y:=y/B) ((Nat.div_lt_iff_lt_mul bp).mpr hx) ((Nat.div_lt_iff_lt_mul bp).mpr hy)
      intro i hi
      rw [← digit_succ, ← digit_succ]
      exact same (i+1) (Nat.succ_lt_succ hi)
    calc
      x = x%B+B*(x/B) := (Nat.mod_add_div x B).symm
      _ = y%B+B*(y/B) := by rw [units,high]
      _ = y := Nat.mod_add_div y B

def code (d m a v : ℕ) :=
  let b := Nat.log 2 (d-v)
  if a=0 then b/2
  else if a=1 then b%2
  else if a=2 then (if 1 ≤ v ∧ v < d then 1 else 0)
  else digit (baseSize m b) (a-3) (Cubic.relative d (depth m b) v)

lemma payload (d m a v b : ℕ) (band : b = Nat.log 2 (d-v)) :
    code d m (a+3) v = digit (baseSize m b) a (Cubic.relative d (depth m b) v) := by
  simp only [code,← band,if_neg (show a+3 ≠ 0 by omega),if_neg (show a+3 ≠ 1 by omega),
    if_neg (show a+3 ≠ 2 by omega),Nat.add_sub_cancel]

lemma digit_bound (d m b r a : ℕ) (band : b=Nat.log 2 (d-r)) (large : 48 ≤ b) :
    code d m a r ≤ b/2 ∧
      ((a=0 ∧ code d m a r=b/2) ∨ (a≠0 ∧ code d m a r ≤ m-b+2)) := by
  by_cases early : a < 3
  · simp only [code,← band]
    split_ifs <;> omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show 3 ≤ a by omega)
  rw [Nat.add_comm] at hi
  rw [hi,payload d m i r b band]
  have pos : 0 < baseSize m b := by unfold baseSize; omega
  have bound : digit (baseSize m b) i (Cubic.relative d (depth m b) r) < baseSize m b :=
    Nat.mod_lt _ pos
  have ub : baseSize m b ≤ b/2+1 ∧ baseSize m b ≤ m-b+3 :=
    ⟨min_le_left _ _,min_le_right _ _⟩
  omega

lemma class_equal (d m b r v : ℕ) (rp : 1 ≤ r) (rd : r < d)
    (band : b=Nat.log 2 (d-r)) (large : 48 ≤ b)
    (same : ∀ a < 300, code d m a v=code d m a r) :
    Cubic.tag d v=Cubic.tag d r ∧
      Cubic.relative d (depth m b) v=Cubic.relative d (depth m b) r := by
  have half := same 0 (by decide)
  have parity := same 1 (by decide)
  have flag := same 2 (by decide)
  change Nat.log 2 (d-v)/2=Nat.log 2 (d-r)/2 at half
  change Nat.log 2 (d-v)%2=Nat.log 2 (d-r)%2 at parity
  change (if 1 ≤ v ∧ v < d then 1 else 0)=(if 1 ≤ r ∧ r < d then 1 else 0) at flag
  have valid : 1 ≤ v ∧ v < d := by
    by_contra bad
    rw [if_neg bad,if_pos (And.intro rp rd)] at flag
    omega
  have vb : b=Nat.log 2 (d-v) := by omega
  constructor
  · unfold Cubic.tag
    rw [if_pos valid,if_pos (And.intro rp rd),← band,← vb]
  have pos : 0 < baseSize m b := by unfold baseSize; omega
  have cap := capacity m b large
  apply digits_injective (baseSize m b) 297 _ _ pos
    (lt_of_lt_of_le (Cubic.relative_limit d (depth m b) v valid.1 valid.2) cap)
    (lt_of_lt_of_le (Cubic.relative_limit d (depth m b) r rp rd) cap)
  intro i hi
  rw [← payload d m i v b vb,← payload d m i r b band]
  exact same (i+3) (by omega)

end GateWidth.Thin.Radix

theorem op_3013_class_digits (d m : ℕ) :
    ∃ g : ℕ → ℕ → ℕ, ∀ b ≤ m, ∀ r : ℕ, 1 ≤ r → r < d →
      b=Nat.log 2 (d-r) → 48 ≤ b →
      (∀ a < 300, g a r ≤ b/2 ∧ ((a=0 ∧ g a r=b/2) ∨ (a≠0 ∧ g a r ≤ m-b+2))) ∧
      ∀ v, (∀ a < 300, g a v=g a r) →
        GateWidth.Thin.Cubic.tag d v=GateWidth.Thin.Cubic.tag d r ∧
        GateWidth.Thin.Cubic.relative d (GateWidth.Thin.Radix.depth m b) v=GateWidth.Thin.Cubic.relative d (GateWidth.Thin.Radix.depth m b) r := by
  refine ⟨GateWidth.Thin.Radix.code d m,?_⟩
  intro b _ r rp rd band large
  exact ⟨fun a _ => GateWidth.Thin.Radix.digit_bound d m b r a band large,
    fun v same => GateWidth.Thin.Radix.class_equal d m b r v rp rd band large same⟩
