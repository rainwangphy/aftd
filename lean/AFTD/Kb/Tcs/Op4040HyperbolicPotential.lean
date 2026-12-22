import AFTD.Prelude

/-!
# op4040_hyperbolic_potential

Topic: combinatorics   Node: 5f8b61ff4eb9

Provenance: helper lemma. OP-4040. IN-2560. Mixed radial midpoint construction for constant distance sums related to arXiv:2612.17520 and arXiv:2612.00830.

For P positive and b real, the potential b²+P(P+1)/sinh² x is positive and has nonpositive derivative for x positive.
-/

open Real

theorem op4040_hyperbolic_potential (P b : ℝ) (hp : 0 < P) :
    let Q := fun x : ℝ => b^2 + P*(P+1)/(Real.sinh x)^2
    ∃ R : ℝ → ℝ, ∀ x : ℝ, 0 < x → 0 < Q x ∧ HasDerivAt Q (R x) x ∧ R x ≤ 0 := by
  intro Q
  refine ⟨deriv Q,fun t ht => ?_⟩
  have hs := sinh_pos_iff.mpr ht
  have hc := cosh_pos t
  have dQ := ((((hasDerivAt_sinh t).pow 2).inv (by simp only [Pi.pow_apply]; positivity)).const_mul
    (P*(P+1))).const_add (b^2)
  have eq : Q = (fun t => b^2 + P*(P+1)*((sinh t)^2)⁻¹) := by
    funext a; simp [Q,div_eq_mul_inv]
  rw [eq]
  refine ⟨by positivity,dQ.differentiableAt.hasDerivAt,?_⟩
  refine dQ.deriv.trans_le ?_
  simp only [Pi.pow_apply]
  push_cast
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
