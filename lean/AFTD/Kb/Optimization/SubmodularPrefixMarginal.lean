import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularPermPrefix

/-!
# submodular_prefix_marginal

Topic: submodular   Node: b6e5d00d4322

Provenance: formalization of a published result. Source: arXiv:2612.43047 Section 3.3, line 664

For a set function f : Finset (Fin n) → ℝ and a permutation π : Equiv.Perm (Fin n), the prefix marginal change at index i : Fin n is submodular_prefix_marginal f π i = f (submodular_perm_prefix π (i.val + 1)) - f (submodular_perm_prefix π i.val).
-/

/-- The prefix marginal change along a permutation. -/
def submodular_prefix_marginal {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) (i : Fin n) : ℝ := f (submodular_perm_prefix π (i.val + 1)) - f (submodular_perm_prefix π i.val)
