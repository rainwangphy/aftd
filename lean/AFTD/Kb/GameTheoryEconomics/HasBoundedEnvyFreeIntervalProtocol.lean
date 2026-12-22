import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile

/-!
# has_bounded_envy_free_interval_protocol

Topic: fair_division   Node: 5ea6ff43619a

Provenance: formalization of a published result. Source: Robertson-Webb query model as in A Deterministic Polynomial-Query Protocol for Envy-Free Cake Cutting, arXiv:2611.30002, and Aziz and Mackenzie, arXiv:1604.03655

For natural numbers n and c: there exist a natural number T and one single protocol p of type RwCakeProtocol n such that p asks at most T queries on every run (rw_cake_queries_le T p) and, for every μ assigning to each agent in Fin n a measure on ℝ and satisfying is_cake_profile, running this same p on μ always ends in a complete envy-free allocation in which each agent gets at most c intervals (rw_cake_envy_free_intervals c μ p). T and p are chosen before μ.
-/

def has_bounded_envy_free_interval_protocol (n c : ℕ) : Prop :=
  ∃ (T : ℕ) (p : RwCakeProtocol n), rw_cake_queries_le T p ∧
    ∀ μ : Fin n → MeasureTheory.Measure ℝ, is_cake_profile μ → rw_cake_envy_free_intervals c μ p
