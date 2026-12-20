import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# perm_pattern_contains

Topic: combinatorics   Node: 8c0279d6e0dc

Provenance: formalization of a published result. Source: arXiv:2612.26975

A permutation σ of Fin n contains a pattern p of Fin k if there exists a strictly monotone function f : Fin k → Fin n such that for all a, b : Fin k, p a < p b if and only if σ (f a) < σ (f b).
-/

/-- A permutation σ of Fin n contains pattern p of Fin k if an order-preserving embedding has the same relative order. -/
def perm_pattern_contains {k n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin k)) : Prop := ∃ f : Fin k → Fin n, StrictMono f ∧ ∀ a b : Fin k, p a < p b ↔ σ (f a) < σ (f b)
