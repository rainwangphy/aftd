import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIsACovering

/-!
# matroid_a_covering_number

Topic: combinatorics   Node: 3b97d0d09e5a

Provenance: formalization of a published result. Source: arXiv:2612.42281

The a-covering number tau_a(M) of a matroid M is the minimum cardinality of a family of flats of rank at most a whose union covers the ground set E(M).
-/

/-- The a-covering number tau_a(M) of a matroid M is the minimum cardinality of a family of flats of rank at most a whose union covers the ground set. -/
noncomputable def matroid_a_covering_number {α : Type*} (M : Matroid α) (a : ℕ) : ℕ := sInf {k : ℕ | ∃ C : Finset (Set α), matroid_is_a_covering M a C ∧ C.card = k}
