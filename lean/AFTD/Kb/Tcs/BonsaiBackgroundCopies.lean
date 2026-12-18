import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_background_copies

Topic: combinatorics   Node: 99305a7a73e7

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for reconstruction under repeated forest grafting with a fixed background.

An inclusive ancestor order on k times the cardinality of U plus the cardinality of V plus one vertices. There is a root above a disjoint family of k+1 descendant-closed blocks covering the other vertices. The block at zero is isomorphic to the induced order on V and the remaining blocks are isomorphic to the induced order on U.
-/

def bonsai_background_copies {n N : ℕ} (A : Fin n → Fin n → Prop) (U V : Finset (Fin n))
    (k : ℕ) (R : Fin N → Fin N → Prop) : Prop :=
  is_bonsai_ancestor_order R ∧ N = k * U.card + V.card + 1 ∧
  ∃ r : Fin N, (∀ x, R r x) ∧ ∃ W : Fin (k+1) → Finset (Fin N),
    Finset.univ.biUnion W = Finset.univ.erase r ∧
    (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
    (∀ i, ∀ x ∈ W i, ∀ y, R x y → y ∈ W i) ∧
    ∀ i, let S := if i = 0 then V else U
         ∃ e : Fin n → Fin N, Set.BijOn e (↑S) (↑(W i)) ∧
           ∀ x ∈ S, ∀ y ∈ S, A x y ↔ R (e x) (e y)
