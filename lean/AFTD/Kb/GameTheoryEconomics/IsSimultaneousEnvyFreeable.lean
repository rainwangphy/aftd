import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# is_simultaneous_envy_freeable

Topic: fair_division   Node: 2a1a17aba84a

Provenance: formalization of a published result. Source: arXiv:2612.47109 Def. 4

An allocation A : Fin m → Fin n of m goods among n agents is simultaneously envy-freeable with respect to additive subjective valuations v : Fin n → Fin m → ℝ and additive market valuation c : Fin m → ℝ if A is envy-freeable under v and envy-freeable under the common valuation c, via separate nonnegative payment vectors in each dimension.
-/

/-- An allocation is simultaneously envy-freeable if it is envy-freeable under subjective valuations and under market valuation via independent payments. -/
def is_simultaneous_envy_freeable {m n : ℕ} (v : Fin n → Fin m → ℝ) (c : Fin m → ℝ)
    (A : Fin m → Fin n) : Prop :=
  allocation_is_envy_freeable (fun i => additive_valuation (v i)) A ∧
  allocation_is_envy_freeable (fun _ => additive_valuation c) A
