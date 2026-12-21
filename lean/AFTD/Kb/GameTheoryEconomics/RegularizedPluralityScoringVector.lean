import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RegularizedPluralityScoreU

/-!
# regularized_plurality_scoring_vector

Topic: social_choice   Node: e450b77dd24e

Provenance: original. Related work: arXiv:2610.26535

Given a natural number m and a rational number β, regularized_plurality_scoring_vector m β is the scoring vector from Fin m to ℚ mapping index i to 1 if i.val = 0, and to regularized_plurality_score_u m β if i.val ≠ 0.
-/

/-- The positional scoring vector (1, u, ..., u) for regularized plurality. -/
def regularized_plurality_scoring_vector (m : ℕ) (β : ℚ) : Fin m → ℚ := fun i => if i.val = 0 then 1 else regularized_plurality_score_u m β
