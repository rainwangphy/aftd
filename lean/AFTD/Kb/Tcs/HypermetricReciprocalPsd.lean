import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricExponentialPsd

/-!
# hypermetric_reciprocal_psd

Topic: combinatorics   Node: 356ab71108b3

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4, helper for the sign of stationary coordinates by reversing the transfer between the two index sets.

For a strictly positive real matrix D with rᵢ+rⱼ−Dᵢⱼ positive semidefinite for some r, the entrywise reciprocal of D is positive semidefinite.
-/

open Matrix Finset MeasureTheory in
theorem hypermetric_reciprocal_psd {I : Type*} [Fintype I] (D : Matrix I I ℝ)
    (r : I → ℝ) (h : (Matrix.of fun i j => r i + r j - D i j).PosSemidef)
    (hp : ∀ i j, 0 < D i j) :
    (Matrix.of fun i j => (D i j)⁻¹).PosSemidef := by
  have hs (i j) : D j i = D i j := by
    have p : r j + r i - D j i = r i + r j - D i j := by
      simpa using h.isHermitian.apply i j
    linarith
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,fun v => ?_⟩
  · ext i j
    simp [hs i j]
  let g (i j : I) (t : ℝ) := v i * (Real.exp (-(D i j)*t) * v j)
  have integr (i j) : IntegrableOn (g i j) (Set.Ioi 0) := by
    have h' : Integrable (fun t : ℝ => Real.exp (-(D i j) * t))
        (volume.restrict (Set.Ioi 0)) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hp i j)) 0
    exact (h'.mul_const (v j)).const_mul (v i)
  have value (i j) : (∫ t in Set.Ioi (0:ℝ), g i j t) = v i * ((D i j)⁻¹ * v j) := by
    unfold g
    rw [integral_const_mul,integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr (hp i j))]
    simp
  have nn : 0 ≤ ∫ t in Set.Ioi (0:ℝ), ∑ i, ∑ j, g i j t := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have e := (hypermetric_exponential_psd D r h t (le_of_lt ht)).dotProduct_mulVec_nonneg v
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum,Pi.star_apply] at e
    simpa only [g,neg_mul,mul_comm t] using e
  rw [integral_finsetSum] at nn
  · have e (i) : (∫ t in Set.Ioi (0:ℝ), ∑ j, g i j t) = ∑ j, v i * ((D i j)⁻¹ * v j) := by
      rw [integral_finsetSum]
      · exact sum_congr rfl fun j _ => value i j
      · exact fun j _ => integr i j
    simp_rw [e] at nn
    simpa only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, mul_sum, Pi.star_apply] using nn
  · exact fun i _ => integrable_finsetSum _ fun j _ => integr i j
