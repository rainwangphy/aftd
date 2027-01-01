import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricPowerCrossGap
import AFTD.Kb.Tcs.HypermetricBalancedLogDefect
import AFTD.Kb.Tcs.HypermetricCostLowerBound
import AFTD.Kb.Tcs.HypermetricTwoLevelLogSum

/-!
# hypermetric_no_fixed_power_coupling

Topic: combinatorics   Node: d7cd09ba9920

Provenance: original. Related work: OP-4383, obstruction to proving arXiv:2612.38194 Conjecture 1.6 by a universal fixed-power mean of cross-ratios. The arrays come from a rank-two matrix 11ᵀ−uzzᵀ with z=(w,v), and hypermetric_feasible_coupling supplies nonempty marginal constraints.

For each real p>0 there are a positive natural m and 0<u≤1/64 with the following property. Put J=Fin m × Fin 3, I=Option J. Let vⱼ=2 for second index 0 and −1 otherwise. Set w(none)=0 and w(some j)=−vⱼ. Define Aᵢₖ=1−uwᵢwₖ, Bⱼₗ=(1−uvⱼvₗ)/(1+δⱼₗ), Xᵢⱼ=1−uwᵢvⱼ. For every real nonnegative array Gᵢₖⱼₗ on I×I×J×J with marginals on ik, jl, ij, kl equal respectively to 1−δᵢₖ, 1+δⱼₗ, 1, 1, the sum over all i,k,j,l of Gᵢₖⱼₗ times (Aᵢₖ Bⱼₗ/(Xᵢⱼ Xₖₗ))^p is strictly greater than (3m+1)(3m).
-/

open Finset in
theorem hypermetric_no_fixed_power_coupling (p : ℝ) (hp : 0 < p) :
    ∃ (m : ℕ) (u : ℝ), 0 < m ∧ 0 < u ∧ u ≤ 1/64 ∧
    let v := fun j : Fin m × Fin 3 => if j.2 = 0 then (2:ℝ) else -1
    let w : Option (Fin m × Fin 3) → ℝ := fun i => i.elim 0 (fun j => -v j)
    let A := fun i k => 1 - u * (w i * w k)
    let B := fun j l => (1 - u * (v j * v l)) / (if j = l then 2 else 1)
    let X := fun i j => 1 - u * (w i * v j)
    ∀ G : Option (Fin m × Fin 3) → Option (Fin m × Fin 3) → Fin m × Fin 3 → Fin m × Fin 3 → ℝ, (∀ i k j l, 0 ≤ G i k j l) →
    (∀ i k, (∑ j, ∑ l, G i k j l) = if i = k then 0 else 1) →
    (∀ j l, (∑ i, ∑ k, G i k j l) = if j = l then 2 else 1) →
    (∀ i j, (∑ k, ∑ l, G i k j l) = 1) →
    (∀ k l, (∑ i, ∑ j, G i k j l) = 1) →
    ((3:ℝ) * m + 1) * (3 * m) <
    ∑ i, ∑ k, ∑ j, ∑ l, G i k j l * (A i k * B j l / (X i j * X k l)) ^ p := by
  let u := min (min (1/64) (p/1000000)) (1/p)
  have hu : 0 < u := by unfold u; positivity
  have h1 : u ≤ 1/64 := le_trans (min_le_left _ _) (min_le_left _ _)
  have h2 : u ≤ p/1000000 := le_trans (min_le_left _ _) (min_le_right _ _)
  have h3 : p*u ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (min_le_right _ _)
  obtain ⟨m,hm⟩ := exists_nat_gt (1000/(p*u^2))
  have hm0 : (0:ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1000 < (m:ℝ)*(p*u^2) := (div_lt_iff₀ (by positivity : 0<p*u^2)).mp hm
  refine ⟨m,u,by exact_mod_cast hm0,hu,h1,?_⟩
  intro v w A B X G g ga gb gc gd
  have vb (j) : v j = 2 ∨ v j = -1 := by unfold v; split <;> simp
  have wb (i) : w i = 0 ∨ w i = -2 ∨ w i = 1 := by
    cases i with
    | none => exact Or.inl rfl
    | some j =>
      change -v j = 0 ∨ -v j = -2 ∨ -v j = 1
      rcases vb j with h|h <;> simp [h]
  have a (i) : |w i| ≤ 2 := by rcases wb i with h|h|h <;> rw [h] <;> norm_num
  have b (j) : |v j| ≤ 2 := by rcases vb j with h|h <;> rw [h] <;> norm_num
  have sep (i j) : 1 ≤ |w i - v j| := by
    rcases wb i with h|h|h <;> rcases vb j with t|t <;> rw [h,t] <;> norm_num
  let R := fun i k j l => (A i k * B j l / (X i j * X k l)) ^ p
  have step (i k j l) : 1 + p * (Real.log (A i k) + Real.log (B j l) -
      Real.log (X i j) - Real.log (X k l)) + (p*u)^2/256 ≤ R i k j l := by
    exact hypermetric_power_cross_gap p u (w i) (v j) (w k) (v l) hp hu h1 h3
      (a i) (b j) (a k) (b l) (sep i l) (by rw [abs_sub_comm]; exact sep k j)
      (if j = l then 2 else 1) (by split <;> simp)
  have lower := hypermetric_cost_lower_bound A B X G g ga gb gc gd p _ R step
  apply lt_of_lt_of_le _ lower
  have e := hypermetric_two_level_log_sum m u hu h1
  change (∑ i, ∑ k, if i = k then 0 else Real.log (A i k)) +
      (∑ j, ∑ l, (if j = l then 2 else 1) * Real.log (B j l)) -
      2 * (∑ i, ∑ j, Real.log (X i j)) = _ at e
  rw [e]
  simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,
    Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  have log2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have e1 := hypermetric_balanced_log_defect p u hu h1 h2
  have mpos := mul_pos hp hm0
  linarith only [mul_le_mul_of_nonneg_left e1 (show 0 ≤ 2*p*m^2 by positivity),
    mul_le_mul_of_nonneg_left log2 (show 0 ≤ 6*p*m by positivity),
    mul_lt_mul_of_pos_left hm1 mpos, mul_nonneg (sq_nonneg (p*u)) hm0.le,
    mul_nonneg (sq_nonneg (p*u)) (sq_nonneg (m:ℝ))]
