import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.Op3583QuarticMaxRadius
import AFTD.Kb.Tcs.Op3583QuarticDesign

/-!
# constant_distance_potential_eighth_power_rigidity

Topic: combinatorics   Node: 3a3ba940e81b

Provenance: original. Related work: OP-3583, arXiv:2612.17520, Conjecture 4.3 with p = 4. Theorems 2.4 and 4.1 cover p = 3 and p = 5. Here a test at a point of maximum radius yields a one-sided quartic inequality.

Let d and N be natural numbers with d ≥ 2. Let a be an indexed family of N points in real Euclidean d-space, allowing repetitions, and let c be a point and R a positive real number. Suppose some a_i differs from c and the sum over i of the eighth powers of the distances from x to a_i is constant for all x with distance R from c. Then spherical_design_fisher_number d 4 is at most the number of indices i with a_i different from c. If N equals spherical_design_fisher_number d 4, a is injective and there is a real r > 0 such that every a_i has distance r from c and, for each natural j from 1 to 4 and every unit vector u, the sum of the j-th powers of the inner products of u with (a_i − c)/r is zero for odd j and N times the product of (2l+1)/(d+2l) for l from 0 to j/2−1 for even j.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

theorem constant_distance_potential_eighth_power_rigidity (d N : ℕ) (hd : 2 ≤ d)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ 8) = K) :
    spherical_design_fisher_number d 4 ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = spherical_design_fisher_number d 4 → Function.Injective a ∧
      ∃ r : ℝ, 0 < r ∧ (∀ i, ‖a i - c‖ = r) ∧
        ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
          (∑ i, (inner ℝ u ((r⁻¹) • (a i - c))) ^ j) =
            if Even j then (N : ℝ) * ∏ l ∈ Finset.range (j/2),
              ((2*(l : ℝ)+1) / ((d : ℝ)+2*(l : ℝ))) else 0) := by
  classical
  obtain ⟨i₀,hi₀⟩ := ha
  have hN : 0 < N := by have := i₀.isLt; omega
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => ‖a i - c‖) ⟨i₀,mem_univ _⟩
  let r := ‖a j-c‖
  have hr : 0 < r := lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hi₀)) (hj i₀ (mem_univ _))
  let v := fun i => r⁻¹ • (a i-c)
  let A := R^2 + r^2
  let z := fun i => (R^2+‖a i-c‖^2) / A
  let t := 2*R*r / A
  have hA : 0 < A := by unfold A; positivity
  have ht : 0 < t := by unfold t; positivity
  have ht' : t^2 ≤ 1 := by
    have ht1 : t ≤ 1 := (div_le_iff₀ hA).mpr (by unfold A; nlinarith [sq_nonneg (R-r)])
    nlinarith
  have hv i : ‖v i‖ = r⁻¹ * ‖a i-c‖ := by
    rw [show v i = r⁻¹ • (a i-c) from rfl,norm_smul,Real.norm_of_nonneg (by positivity)]
  have hle i : ‖a i-c‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) (hj i (mem_univ _)) _
  have hz i : ‖v i‖^2 ≤ z i := by
    rw [hv]
    apply (le_div_iff₀ hA).mpr
    unfold A
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (hle i) (sq_nonneg R)]
  have hz' i : z i ≤ 1 := (div_le_iff₀ hA).mpr (by unfold A; linarith [hle i])
  have hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      (∑ i, (z i - t * inner ℝ x (v i))^4) = K := by
    obtain ⟨K,hK⟩ := hconst
    refine ⟨K / A^4, fun x hx => ?_⟩
    have hu : ‖c+R • x-c‖ = R := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le,hx,mul_one]
    rw [← hK _ hu,sum_div]
    apply sum_congr rfl
    intro i _
    rw [show 8 = 2*4 from rfl,pow_mul,← div_pow,
      show c+R • x-a i = R • x-(a i-c) by abel,norm_sub_sq_real,norm_smul,
      Real.norm_of_nonneg hR.le,hx,real_inner_smul_left]
    dsimp only [z,v,t]
    rw [real_inner_smul_right]
    congr 1
    field_simp
    <;> ring
  have hvj : ‖v j‖ = 1 := by rw [hv]; exact inv_mul_cancel₀ hr.ne'
  obtain ⟨hb,he⟩ := op3583_quartic_max_radius hd v z t ht ht' hz hz' hc j hvj
  have hs : {i : Fin N | v i ≠ 0} = {i : Fin N | a i ≠ c} := by
    ext i
    simp [v,hr.ne',sub_eq_zero]
  rw [hs] at hb
  refine ⟨hb, fun h => ?_⟩
  obtain ⟨hv',hz1,hinj⟩ := he h
  refine ⟨fun i l hil => hinj (by simp only [v,hil]),r,hr,?_,
    op3583_quartic_design hd v z t ht hc hN hv' hz1⟩
  intro i
  have h := hv' i
  rw [hv] at h
  field_simp at h
  exact h
