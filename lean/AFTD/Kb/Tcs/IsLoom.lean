import AFTD.Prelude

/-!
# is_loom

Topic: combinatorics   Node: 015f7778a76b

Provenance: formalization of a published result. Source: arXiv:2612.30945, Section 1, lines 155-167

A pair of hypergraphs (A, B) is an (r, s)-loom if A and B are nonempty, A is r-uniform, B is s-uniform, B is the set of all covers of A of size s, A has no covers of size strictly less than s, A is the set of all covers of B of size r, B has no covers of size strictly less than r, and |eA ∩ eB| = 1 for all eA ∈ A and eB ∈ B.
-/

/-- An (r, s)-loom is a pair of hypergraphs (A, B) such that each is the family of all minimum covers of the other and they are orthogonal. -/
def is_loom {V : Type*} [DecidableEq V] (r s : ℕ) (A B : Finset (Finset V)) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧
  (∀ e ∈ A, e.card = r) ∧
  (∀ e ∈ B, e.card = s) ∧
  ((A.biUnion id).powerset.filter fun C => C.card = s ∧ ∀ e ∈ A, (e ∩ C).Nonempty) = B ∧
  (∀ k ∈ Finset.range s, ((A.biUnion id).powerset.filter fun C => C.card = k ∧ ∀ e ∈ A, (e ∩ C).Nonempty) = ∅) ∧
  ((B.biUnion id).powerset.filter fun C => C.card = r ∧ ∀ e ∈ B, (e ∩ C).Nonempty) = A ∧
  (∀ k ∈ Finset.range r, ((B.biUnion id).powerset.filter fun C => C.card = k ∧ ∀ e ∈ B, (e ∩ C).Nonempty) = ∅) ∧
  ∀ eA ∈ A, ∀ eB ∈ B, (eA ∩ eB).card = 1
