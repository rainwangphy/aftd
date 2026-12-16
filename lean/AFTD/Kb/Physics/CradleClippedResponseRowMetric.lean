import AFTD.Prelude
import AFTD.Kb.Physics.CradleTrialWeightTails

/-!
# cradle_clipped_response_row_metric

Topic: classical_mechanics   Node: 727845feeec7

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. For h=l−i positive truncate endpoints at n, and use |A_l−A_i|≤M h/n by summing steps and j|A_l−A_i|≤2M. Put J=n/min(h,n). Multiply the squared difference by J²+j² to bound it by 5M² and apply the total mass in cradle_trial_weight_tails at R=1. Use 2^L≤4n.

Let n≥1 and n+1≤2^L≤2(n+1). Rows A indexed by natural numbers have n+1 real entries, start at zero and are constant from n onwards. Assume M>0 with n times every absolute entry increment at most M and j times the absolute entry in column j at most M. Then squared distances of rows i≤l<2^L are bounded by (10M)²(l−i)/2^L.
-/

open Finset

theorem cradle_clipped_response_row_metric {n L : ℕ} (pn : 1 ≤ n)
    (lo : n+1 ≤ 2^L) (hi : 2^L ≤ 2*(n+1))
    {A : ℕ → Fin (n+1) → ℝ} {M : ℝ} (pm : 0 < M)
    (start : ∀ j, A 0 j=0)
    (stop : ∀ i, n ≤ i → A i=A n)
    (step : ∀ i, i < n → ∀ j, (n:ℝ)*|A (i+1) j-A i j| ≤ M)
    (cap : ∀ i j, (j.val:ℝ)*|A i j| ≤ M) :
    ∀ i l : ℕ, i ≤ l → l < 2^L →
      (∑ j, (A l j-A i j)^2) ≤ (10*M)^2*(((l:ℝ)-i)/2^L) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have dist (i l : ℕ) (il : i ≤ l) (j) :
      (n:ℝ)*|A l j-A i j| ≤ ((l:ℝ)-i)*M := by
    induction l, il using Nat.le_induction with
    | base => simp
    | succ l il ih =>
      have h : (n:ℝ)*|A (l+1) j-A l j| ≤ M := by
        rcases lt_or_ge l n with hl|hl
        · exact step l hl j
        rw [stop l hl,stop (l+1) (by omega),sub_self,abs_zero,mul_zero];exact pm.le
      push_cast
      linarith only [h,ih,mul_le_mul_of_nonneg_left
        (abs_sub_le (A (l+1) j) (A l j) (A i j)) np.le]
  intro i l il _
  let r := min i n
  let s := min l n
  have rs : r ≤ s := min_le_min il le_rfl
  have equiv (i) : A i=A (min i n) := by
    rcases le_or_gt i n with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h.le];exact stop i h.le
  have le : (s:ℝ)-r ≤ (l:ℝ)-i := by
    have e : s+i ≤ l+r := by unfold s r;omega
    have t : (s:ℝ)+i ≤ l+r := by exact_mod_cast e
    linarith only [t]
  have up : (2:ℝ)^L ≤ 4*n := by exact_mod_cast (show 2^L ≤ 4*n by omega)
  rw [equiv i,equiv l]
  change (∑ j, (A s j-A r j)^2) ≤ _
  rcases rs.eq_or_lt with eq |lt
  · simp only [eq,sub_self,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr (by exact_mod_cast il)) (by positivity))
  let J := (n:ℝ)/((s:ℝ)-r)
  have diff : 0 < (s:ℝ)-r := sub_pos.mpr (by exact_mod_cast lt)
  have jp : 1 ≤ J := by
    have h : (s:ℝ) ≤ n := by exact_mod_cast (show s ≤ n by unfold s;omega)
    apply (one_le_div diff).mpr
    linarith only [h,Nat.cast_nonneg (α:=ℝ) r]
  have pj : 0 < J := by linarith
  have point (j : Fin (n+1)) :
      J*(A s j-A r j)^2 ≤ 5*M^2*(J/(J^2+(j.val:ℝ)^2)) := by
    have h : J*|A s j-A r j| ≤ M := by
      rw [show J=(n:ℝ)/((s:ℝ)-r) from rfl,div_mul_eq_mul_div,div_le_iff₀ diff,mul_comm M]
      exact dist r s rs j
    have w : (j.val:ℝ)*|A s j-A r j| ≤ 2*M := by
      linarith only [cap s j,cap r j,mul_le_mul_of_nonneg_left (abs_sub (A s j) (A r j))
        (Nat.cast_nonneg (α:=ℝ) j.val)]
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    have w2 := pow_le_pow_left₀ (by positivity) w 2
    rw [mul_pow,sq_abs] at h2 w2
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h2 w2) pj.le]
  have wt := (cradle_trial_weight_tails (by norm_num : (1:ℝ) ≤ 1) jp (n+1)).1
  dsimp only at wt
  rw [←Fin.sum_univ_eq_sum_range] at wt
  have z := sum_le_sum (s:=univ) (fun j _ => point j)
  rw [←mul_sum,←mul_sum] at z
  have z1 := z.trans (mul_le_mul_of_nonneg_left wt (by positivity))
  unfold J at z1
  rw [div_mul_eq_mul_div,div_le_iff₀ diff] at z1
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
  have s0 : 0 ≤ ∑ j, (A s j-A r j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right up s0,z1,mul_le_mul_of_nonneg_left le
    (sq_nonneg M),mul_nonneg (sq_nonneg M) diff.le]
