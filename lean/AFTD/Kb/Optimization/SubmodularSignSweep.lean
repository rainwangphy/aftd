import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularPrefixMarginal

/-!
# submodular_sign_sweep

Topic: submodular   Node: f617c444f16b

Provenance: formalization of a published result. Source: arXiv:2612.43047 Section 3.1, Algorithm 2

For a set function f : Finset (Fin n) → ℝ and a permutation π : Equiv.Perm (Fin n), submodular_sign_sweep f π is the finset of elements π(i) for all i : Fin n such that 0 < submodular_prefix_marginal f π i, defined by filtering Finset.univ and mapping via π.toEmbedding.
-/

/-- The output set of SignSweep along a permutation. -/
noncomputable def submodular_sign_sweep {n : ℕ} (f : Finset (Fin n) → ℝ) (π : Equiv.Perm (Fin n)) : Finset (Fin n) := (Finset.univ.filter (fun i : Fin n => 0 < submodular_prefix_marginal f π i)).map π.toEmbedding
