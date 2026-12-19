import AFTD.Prelude
import AFTD.Kb.Tcs.ConstantDistancePotentialFisherRigidity
import AFTD.Kb.Tcs.SphericalDesignFisherNumber

/-!
# op3583_fourth_power_simplex

Topic: combinatorics   Node: fda01e2ad8a5

Provenance: formalization of a published result. Source: Constant powered-distance sums characterize the regular simplex and the cross-polytope, doi:10.5281/zenodo.24516799, fourth-power statement in the abstract, reference [15] of arXiv:2612.17520. Includes the immediate count by removing center points and padding to d+1 with copies of the center. This is the p=2 case of Conjecture 4.3 in Gram form.

In dimension d≥2 let N indexed points of real Euclidean d-space, allowing repetitions with at least one point different from c, have constant sum of fourth powers of distances on the sphere with center c and radius R>0. At least d+1 indices have point different from c. If N=d+1 then the points form a regular simplex centered at c, meaning that the vectors a_i−c have common norm r>0 and the inner product of any two with distinct indices equals −r²/d.
-/

set_option maxHeartbeats 1200000

theorem op3583_fourth_power_simplex (d N : ℕ) (hd : 2 ≤ d)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    (R : ℝ) (hR : 0 < R) (ha : ∃ i, a i ≠ c)
    (hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - c‖ = R →
      (∑ i, ‖x - a i‖ ^ 4) = K) :
    d+1 ≤ {i : Fin N | a i ≠ c}.ncard ∧
    (N = d+1 → ∃ r : ℝ, 0 < r ∧ (∀ i, ‖a i - c‖ = r) ∧
      ∀ i j : Fin N, i ≠ j → inner ℝ (a i - c) (a j - c) = -(r^2) / (d : ℝ)) := by
  classical
  have count : spherical_design_fisher_number d 2 = d+1 := by
    norm_num [spherical_design_fisher_number,Nat.choose_one_right]
  obtain ⟨bound,rigid⟩ := constant_distance_potential_fisher_rigidity d 2 N hd (by decide)
    a c R hR ha hconst
  rw [count] at bound rigid
  refine ⟨bound,fun hN => ?_⟩
  obtain ⟨_,r,hr,rad,mom⟩ := rigid hN
  refine ⟨r,hr,rad,?_⟩
  intro i j hij
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let u := fun k => r⁻¹ • (a k - c)
  have hu : ‖u i‖ = 1 := by
    rw [show u i = r⁻¹ • (a i - c) from rfl,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr hr).le,rad,inv_mul_cancel₀ hr.ne']
  let w := fun k => inner ℝ (u i) (u k)
  have wi : w i = 1 := by simp [w,hu]
  have first : ∑ k, w k = 0 := by
    simpa [w,u] using mom 1 (by decide) (by decide) (u i) hu
  have second : ∑ k, (w k)^2 = (N:ℝ) * (1 / (d:ℝ)) := by
    simpa [w,u,Finset.prod_range_succ] using mom 2 (by decide) (by decide) (u i) hu
  let f := fun k => ((d:ℝ) * w k + 1)^2
  have total : ∑ k, f k = f i := by
    unfold f
    simp_rw [show ∀ z : ℝ, ((d:ℝ)*z+1)^2 = (d:ℝ)^2 * z^2 + (2*d)*z + 1 by
      intro z; ring]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      second,first,Finset.sum_const,Finset.card_univ,Fintype.card_fin,wi,hN]
    push_cast
    simp only [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have rest := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
  rw [total] at rest
  have zero : ∑ k ∈ Finset.univ.erase i, f k = 0 := by linarith
  have fj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ((d:ℝ) * w k + 1))).mp
    zero j (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩)
  have e : (d:ℝ) * w j + 1 = 0 := sq_eq_zero_iff.mp fj
  simp only [w,u,inner_smul_right,real_inner_smul_left] at e
  field_simp at e ⊢
  linarith
