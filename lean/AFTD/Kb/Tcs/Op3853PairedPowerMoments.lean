import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AllDegreeMoments
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583RadialTerm

/-!
# op3853_paired_power_moments

Topic: combinatorics   Node: 94a133749e7f

Provenance: helper lemma. Helper for antipodal_distance_potential_projective_rigidity (OP-3853), an antipodal extension of the distance potential bound in arXiv:2612.17520 §4.4. This proof uses the AFTD OP-3583 radial transport technique of 2026-12-17.

Given the order-p angular expansion in dimension d≥2 and nonzero sources with constant paired distance potential on a sphere of radius R>0, let rᵢ=‖aᵢ‖/R, tᵢ=(rᵢ+1/rᵢ)/2 and vᵢ=aᵢ/‖aᵢ‖. Then rᵢ>0, tᵢ≥1 and the vᵢ are unit vectors. For each j<p, the sum of the paired Hₚ₋ⱼ modes in every unit direction vanishes with weights rᵢᵖ times the jth radial term at tᵢ.
-/

open Finset
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000

theorem op3853_paired_power_moments {d p N : ℕ} (hd : 2 ≤ d)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+(d:ℝ)-2)*H m z)
    (hexp : ∀ t ≥ 1, ∀ u : ℝ, (t-u)^p =
      ∑ j ∈ range (p+1), op3583_expansion_coefficient d p j t * H (p-j) u)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (R : ℝ) (hR : 0 < R) (ha : ∀ i, a i ≠ 0)
    (hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = R →
      (∑ i, (‖x - a i‖ ^ (2*p) + ‖x + a i‖ ^ (2*p))) = K) :
    let r := fun i => ‖a i‖/R
    let t := fun i => (r i + (r i)⁻¹)/2
    let v := fun i => ‖a i‖⁻¹ • a i
    (∀ i, 0 < r i) ∧ (∀ i, 1 ≤ t i) ∧ (∀ i, ‖v i‖ = 1) ∧
    ∀ j < p, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r i)^p * op3583_radial_term d p j (t i) *
        (H (p-j) (inner ℝ u (v i)) + H (p-j) (inner ℝ u (-v i)))) = 0 := by
  intro r t v
  have pa (i) := norm_pos_iff.mpr (ha i)
  have hr (i) : 0 < r i := div_pos (pa i) hR
  have ht (i) : 1 ≤ t i := by
    have hi := hr i
    unfold t
    field_simp
    nlinarith [sq_nonneg (r i-1)]
  have hv (i) : ‖v i‖ = 1 := by
    have hi := pa i
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hi.ne'
  let V := Fin.append v (fun i => -v i)
  let r' := Fin.append r r
  let t' := Fin.append t t
  have hv' (i) : ‖V i‖ = 1 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [V,Fin.append_left,hv]
    simp only [V,Fin.append_right,norm_neg,hv]
  have ht' (i) : 1 ≤ t' i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [t',Fin.append_left] using ht j
    simpa only [t',Fin.append_right] using ht j
  obtain ⟨K,hK⟩ := hc
  have scaled : ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
      (∑ i, (r' i)^p * (t' i - inner ℝ u (V i))^p) = C := by
    refine ⟨K/(2*R^2)^p,fun u hu => ?_⟩
    have hru : ‖R • u‖ = R := by
      rw [norm_smul,Real.norm_of_nonneg hR.le,hu,mul_one]
    apply (eq_div_iff (by positivity)).2
    rw [← hK _ hru,Fin.sum_univ_add,← sum_add_distrib,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have hi := pa i
    have em : ‖R • u - a i‖^2 = 2*R^2 * (r i * (t i-inner ℝ u (v i))) := by
      rw [norm_sub_sq_real,hru,real_inner_smul_left]
      dsimp only [t,r,v]
      rw [real_inner_smul_right]
      field_simp
      ring
    have ep : ‖R • u + a i‖^2 = 2*R^2 * (r i * (t i-inner ℝ u (-v i))) := by
      rw [norm_add_sq_real,hru,real_inner_smul_left,inner_neg_right]
      dsimp only [t,r,v]
      rw [real_inner_smul_right]
      field_simp
      ring
    simp only [r',t',V,Fin.append_left,Fin.append_right,pow_mul,em,ep,mul_pow]
    ring
  have modes := op3583_all_degree_moments hd H h0 hact hexp V hv' r' t' ht' scaled
  refine ⟨hr,ht,hv,fun j hj u hu => ?_⟩
  simpa only [Fin.sum_univ_add,V,t',r',Fin.append_left,Fin.append_right,mul_add,sum_add_distrib]
    using modes j hj u hu
