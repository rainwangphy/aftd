import AFTD.Prelude

/-!
# plane_map_incidence

Topic: graphs   Node: 4839d0f3bfb7

Provenance: helper lemma. OP-4809, rotation description of the underlying graph for arXiv:2612.48978 §1. The tail of the oriented root edge is white. The permutations order labeled edges around vertices of each color. Parallel edges are retained by the permutations and give the same adjacency for distance.

For permutations σ,τ on Fin n, PlaneMapVertices σ τ is the disjoint sum of their cycle quotients, including singleton cycles. The simple graph plane_map_incidence σ τ joins the σ-cycle of each label i to its τ-cycle.
-/

abbrev PlaneMapVertices {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :=
  Quotient (Equiv.Perm.SameCycle.setoid σ) ⊕ Quotient (Equiv.Perm.SameCycle.setoid τ)

noncomputable def plane_map_incidence {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    SimpleGraph (PlaneMapVertices σ τ) :=
  SimpleGraph.fromRel fun x y => ∃ i : Fin n,
    x = Sum.inl (Quotient.mk _ i) ∧ y = Sum.inr (Quotient.mk _ i)
