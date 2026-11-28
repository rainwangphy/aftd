import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MisereOutcome
import AFTD.Kb.GameTheoryEconomics.Quaternary0331012Options

/-!
# quaternary_0331012_misere_outcome_comp

Topic: combinatorial_games   Node: 58f4473b0806

Provenance: formalization of a published result. Source: arXiv:2611.29198, Section 2.1 & Theorem 5.4

For fuel, x, y : ℕ, the fuel-bounded misère outcome quaternary_0331012_misere_outcome_comp fuel x y of a two-heap position (x, y) in the quaternary game 0.331012 returns MisereOutcome.N when fuel = 0; and for fuel = fuel' + 1, it returns MisereOutcome.N if x = 0 and y = 0, else returns MisereOutcome.N if there exists p ∈ quaternary_0331012_options x y such that quaternary_0331012_misere_outcome_comp fuel p.1 p.2 = MisereOutcome.P, and MisereOutcome.P otherwise.
-/

/-- Fuel-bounded recursive misère outcome computation for two heaps in 0.331012. -/
def quaternary_0331012_misere_outcome_comp : ℕ → ℕ → ℕ → MisereOutcome
| 0, _, _ => MisereOutcome.N
| fuel + 1, x, y =>
  if x = 0 ∧ y = 0 then MisereOutcome.N
  else if ∃ p ∈ quaternary_0331012_options x y,
    quaternary_0331012_misere_outcome_comp fuel p.1 p.2 = MisereOutcome.P then
    MisereOutcome.N
  else
    MisereOutcome.P
