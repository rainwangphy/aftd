import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Quaternary0331012MisereOutcomeComp
import AFTD.Kb.GameTheoryEconomics.MisereOutcome

/-!
# quaternary_0331012_misere_outcome

Topic: combinatorial_games   Node: ce8af310a605

Provenance: formalization of a published result. Source: arXiv:2611.29198, Section 2.1 & Theorem 5.4

The misère outcome of a two-heap position (x, y) in the quaternary game 0.331012, defined as quaternary_0331012_misere_outcome_comp (x + y) x y.
-/

/-- Misère outcome of a two-heap position in 0.331012. -/
def quaternary_0331012_misere_outcome (x y : ℕ) : MisereOutcome := quaternary_0331012_misere_outcome_comp (x + y) x y
