import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedQueryComplexity
import AFTD.Kb.Tcs.IsEvasive

/-!
# min_randomized_query_complexity_evasive

Topic: complexity_basics   Node: 30df49784d50

Provenance: formalization of a published result. Source: arXiv:2612.04325, Sec. 2

The minimum randomized query complexity among all evasive Boolean functions on n variables.
-/

/-- The minimum randomized query complexity of evasive Boolean functions on n variables. -/
noncomputable def min_randomized_query_complexity_evasive (n : ℕ) : ℕ := sInf {r : ℕ | ∃ f : (Fin n → Bool) → Bool, is_evasive f ∧ randomized_query_complexity f = r}
