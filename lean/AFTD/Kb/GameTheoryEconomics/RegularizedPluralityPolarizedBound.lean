import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RegularizedPluralityScoreU

/-!
# regularized_plurality_polarized_bound

Topic: social_choice   Node: 8342a15331d1

Provenance: original. Related work: arXiv:2610.26535

The polarized profile quadratic distortion value is (√t + √(1+t))² where t = 1 + (m-2)u and u = (1-β)/(1+(m-1)β).
-/

/-- The polarized quadratic distortion lower bound (√t + √(1+t))² for t = 1 + (m-2)u. -/
noncomputable def regularized_plurality_polarized_bound (m : ℕ) (β : ℚ) : ℝ := let u : ℝ := ((regularized_plurality_score_u m β : ℚ) : ℝ)
  let t : ℝ := 1 + (m - 2 : ℝ) * u
  (Real.sqrt t + Real.sqrt (1 + t)) ^ 2
