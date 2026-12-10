import AFTD.Prelude

/-!
# proper_vertex_subsets

Topic: graphs   Node: 25a84610c137

Provenance: formalization of a published result. Source: arXiv:2612.13221, Section 1

For any finite type α with decidable equality, proper_vertex_subsets α is the finset of all non-empty proper sub-finsets S of α (subsets satisfying S.Nonempty and Sᶜ.Nonempty).
-/

/-- The finset of all non-empty proper sub-finsets of a finite type α. -/
def proper_vertex_subsets (α : Type*) [Fintype α] [DecidableEq α] : Finset (Finset α) := Finset.univ.powerset.filter (fun S => S.Nonempty ∧ Sᶜ.Nonempty)
