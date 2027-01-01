import AFTD.Prelude

/-!
# lattice_involution_support

Topic: combinatorics   Node: 8c6cc3eaaffa

Provenance: formalization of a published result. Source: arXiv:2612.45590, Section 2, support, using zero-based indices.

For any natural d, partial order L, family s of order automorphisms indexed by Fin d and x in L, lattice_involution_support s x is the finset of i in Fin d satisfying s i x ≠ x. No involution assumption is needed for the definition.
-/

/-- The set of coordinate automorphisms moving x. -/
noncomputable def lattice_involution_support {d : ℕ} {L : Type*} [PartialOrder L]
    (s : Fin d → L ≃o L) (x : L) : Finset (Fin d) := by
  classical
  exact Finset.univ.filter fun i => s i x ≠ x
