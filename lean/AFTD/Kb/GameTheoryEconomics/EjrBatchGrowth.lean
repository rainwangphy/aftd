import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_batch_growth

Topic: social_choice   Node: f464cb7e10f7

Provenance: helper lemma. OP-22, IN-3649. Multiple prefixes in the prepaid approach to two sizes, arXiv:2007.01795 Section 7.1 Question 2. See experiments 95620 and 95628. Use a single quotient per step. Verify the terminal integer comparison in the kernel. Each prefix multiplies the cumulative lower bound by at least the indicated factor, allowing for truncation.

For X>0 and natural p,S the three inequalities lb(42) X ≤ 10000(p+S), 1089 p ≤ (65·42+3202) S, S ≤ 185 X are inconsistent. Here lb is zero up to index one, at two it is 2400, and at b≥3 it adds the integer part of 1089 times its previous value divided by 65b+3202.
-/

namespace EJRBatch

-- Fold the two summands into a single quotient so that kernel evaluation
-- of each step only needs the previous value once.
private def lbCore : ℕ → ℕ
  | 0 => 2400
  | b + 1 =>
    let d := 65*(b+3)+3202
    (d+1089)*lbCore b / d

def lb : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | b + 2 => lbCore b

lemma lb_zero : lb 0 = 0 := rfl
lemma lb_one : lb 1 = 0 := rfl
lemma lb_two : lb 2 = 2400 := rfl

lemma lb_step (b : ℕ) :
    lb (b+3) = lb (b+2) + 1089*lb (b+2)/(65*(b+3)+3202) := by
  let d := 65*(b+3)+3202
  let l := lb (b+2)
  have hd : 0 < d := by dsimp [d]; omega
  change (d+1089)*l/d = l + 1089*l/d
  apply Nat.le_antisymm
  · have hi : 1089*l < (1089*l/d+1)*d :=
      (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    change (d+1089)*l < (l + 1089*l/d + 1)*d
    linarith only [hi]
  · apply (Nat.le_div_iff_mul_le hd).mpr
    have lo := Nat.div_mul_le_self (1089*l) d
    linarith only [lo]

lemma growth {b X p S R : ℕ}
    (prev : lb b*X ≤ 10000*(p+S))
    (init : b+1=2 → 32*X ≤ 33*4*R)
    (bound : 2≤b+1 → 1089*(p+S) ≤ (65*(b+1)+3202)*R) :
    lb (b+1)*X ≤ 10000*(p+S+R) := by
  cases b with
  | zero =>
    change 0*X ≤ 10000*(p+S+R)
    omega
  | succ b =>
    cases b with
    | zero =>
      have h := init rfl
      change 2400*X ≤ 10000*(p+S+R)
      omega
    | succ b =>
      let d := 65*(b+3)+3202
      have hd : 0 < d := by dsimp [d]; omega
      have inc : 1089*(p+S) ≤ d*R := bound (by omega)
      change lb (b+2)*X ≤ 10000*(p+S) at prev
      change lb (b+3)*X ≤ 10000*(p+S+R)
      have quot : lb (b+3)*d ≤ (d+1089)*lb (b+2) := by
        change ((d+1089)*lb (b+2)/d)*d ≤ (d+1089)*lb (b+2)
        exact Nat.div_mul_le_self _ _
      apply Nat.le_of_mul_le_mul_left _ hd
      calc
        d*(lb (b+3)*X) = lb (b+3)*d*X := by ring
        _ ≤ (d+1089)*lb (b+2)*X := Nat.mul_le_mul_right _ quot
        _ = (d+1089)*(lb (b+2)*X) := by ring
        _ ≤ (d+1089)*(10000*(p+S)) := Nat.mul_le_mul_left _ prev
        _ = d*(10000*(p+S)) + 10000*(1089*(p+S)) := by ring
        _ ≤ d*(10000*(p+S)) + 10000*(d*R) :=
          Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ inc)
        _ = d*(10000*(p+S+R)) := by ring

set_option maxRecDepth 4096 in
lemma growth_check : 10000*((65*42+3202+1089)*185) < 1089*lb 42 := by
  decide +kernel

end EJRBatch

open EJRBatch

theorem ejr_batch_growth {X p S : ℕ} (pos : 0<X)
    (h : lb 42*X ≤ 10000*(p+S))
    (bound : 1089*p ≤ (65*42+3202)*S) (lim : S ≤ 185*X) : False := by
  have total : 1089*(p+S) ≤ (65*42+3202+1089)*S := by
    rw [mul_add, add_mul]
    exact Nat.add_le_add bound le_rfl
  apply (not_le_of_gt (Nat.mul_lt_mul_of_pos_right growth_check pos))
  calc
    1089*lb 42*X = 1089*(lb 42*X) := by ring
    _ ≤ 1089*(10000*(p+S)) := Nat.mul_le_mul_left _ h
    _ = 10000*(1089*(p+S)) := by ring
    _ ≤ 10000*((65*42+3202+1089)*S) := Nat.mul_le_mul_left _ total
    _ ≤ 10000*((65*42+3202+1089)*(185*X)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lim)
    _ = 10000*((65*42+3202+1089)*185)*X := by ring
