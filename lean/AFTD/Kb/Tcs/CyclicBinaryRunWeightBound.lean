import AFTD.Prelude
import AFTD.Kb.Tcs.Weight

/-!
# cyclic_binary_run_weight_bound

Topic: graphs   Node: 29d02459e136

Provenance: helper lemma. Helper for the lower bound in OP-4039, proposed here after the existence theorem in arXiv:2612.24444, Theorem 1.12.

For 0 ≤ z ≤ 1, give each binary word on Fin n weight (4/5) raised to its number of ones times z raised to the number of ones with a cyclically preceding zero. The total weight is at most 5 exp(4zn).
-/

open Finset
namespace CycleRun
variable {n : ℕ}

def prev (b : Bool) (w : Fin n → Bool) (i : Fin n) : Bool :=
  if h : 0 < i.val then w ⟨i.val-1,by omega⟩ else b

noncomputable def weight (z : ℝ) (b : Bool) (w : Fin n → Bool) : ℝ :=
  ∏ i, (if w i then (4/5 : ℝ) * (if prev b w i then 1 else z) else 1)

lemma rec_weight (z : ℝ) (b c : Bool) (w : Fin n → Bool) :
    weight z b (Fin.cons c w : Fin (n+1) → Bool) =
      (if c then (4/5 : ℝ) * (if b then 1 else z) else 1) * weight z c w := by
  have h (i : Fin n) : prev b (Fin.cons c w : Fin (n+1) → Bool) i.succ = prev c w i := by
    obtain ⟨i,hi⟩ := i
    cases i <;> simp [prev]
    rename_i j
    exact Fin.cons_succ (α := fun _ : Fin (n+1) => Bool) c w ⟨j,by omega⟩
  unfold weight
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,h]
  simp [prev]

lemma transfer (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (b : Bool) :
    (∑ w : Fin n → Bool, weight z b w) ≤ (if b then 5 else 1) * (1+4*z)^n := by
  induction n generalizing b with
  | zero => cases b <;> simp [weight] <;> norm_num
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    rw [← e.sum_comp (fun w => weight z b w), Fintype.sum_prod_type,Fintype.sum_bool]
    change (∑ w : Fin n → Bool, weight z b (Fin.cons true w : Fin (n+1) → Bool)) +
      (∑ w : Fin n → Bool, weight z b (Fin.cons false w : Fin (n+1) → Bool)) ≤ _
    simp only [rec_weight, if_true, Bool.false_eq_true, if_false, one_mul, ← mul_sum]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih true) (by split <;> positivity))
      (ih false)).trans ?_
    rw [pow_succ]
    cases b <;> simp only [if_true,Bool.false_eq_true,if_false]
    · exact le_of_eq (by ring)
    · nlinarith [show 0 ≤ z * (1+4*z)^n by positivity]

lemma cycle_le (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (w : Fin n → Bool) :
    (4/5 : ℝ) ^ (univ.filter fun i => w i = true).card *
    z ^ (univ.filter fun i => w i = true ∧ w ((finRotate n).symm i) = false).card ≤
    weight z true w := by
  rw [← prod_const, ← prod_const,prod_filter,prod_filter,← prod_mul_distrib]
  apply prod_le_prod
  · intros; split_ifs <;> positivity
  intro i _
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero =>
      simp [prev]
      split_ifs <;> simp_all <;> linarith
    | succ j =>
      have e : (finRotate (n+1)).symm ⟨j+1,hi⟩ = ⟨j,by omega⟩ :=
        (Equiv.symm_apply_eq _).mpr (finRotate_of_lt (show j < n by omega)).symm
      rw [e]
      simp [prev]
      split_ifs <;> simp_all

end CycleRun

theorem cyclic_binary_run_weight_bound (n : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (∑ w : Fin n → Bool, (4/5 : ℝ) ^ (univ.filter fun i => w i = true).card *
      z ^ (univ.filter fun i => w i = true ∧ w ((finRotate n).symm i) = false).card)
      ≤ 5 * Real.exp (4*z*n) := by
  refine (sum_le_sum (fun w _ => CycleRun.cycle_le z hz hz' w)).trans
    ((CycleRun.transfer n z hz true).trans ?_)
  simp only [if_true]
  rw [mul_comm (4*z), Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by simpa [add_comm] using Real.add_one_le_exp (4*z)) n) (by norm_num)
