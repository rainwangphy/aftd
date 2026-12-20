import AFTD.Prelude
import AFTD.Kb.Tcs.PosetPermIsLinearExtension

/-!
# poset_linear_extensions

Topic: combinatorics   Node: e0618dc5e4c4

Provenance: formalization of a published result. Source: arXiv:2612.29035 Section 1

The finite set of all linear extensions of a binary relation `le` on `Fin n`, defined as the set of all permutations `σ` of `Fin n` such that `poset_perm_is_linear_extension le σ` holds.
-/

/-- The set of linear extensions of a relation on Fin n, represented as permutations. -/
noncomputable def poset_linear_extensions {n : ℕ} (le : Fin n → Fin n → Prop) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (poset_perm_is_linear_extension le)
