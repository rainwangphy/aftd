import AFTD.Prelude
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder

/-!
# bonsai_root_copies

Topic: combinatorics   Node: d5509f7c8fa4

Provenance: helper lemma. OP-3598. The family used in bonsai_repeated_forest_rigidity, motivated by experiment 66167.

R is a rooted ancestor order of size k times the cardinality of U plus one. Removing its root leaves k pairwise disjoint blocks covering every other vertex. Each is closed under descendants and isomorphic to the restriction of A to U.
-/

def bonsai_root_copies {n N : ℕ} (A : Fin n → Fin n → Prop) (U : Finset (Fin n))
    (k : ℕ) (R : Fin N → Fin N → Prop) : Prop :=
  is_bonsai_ancestor_order R ∧ N = k * U.card + 1 ∧
    ∃ r : Fin N, (∀ x, R r x) ∧ ∃ W : Fin k → Finset (Fin N),
      (Finset.univ.biUnion W = Finset.univ.erase r) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      (∀ i, ∀ x ∈ W i, ∀ y, R x y → y ∈ W i) ∧
      ∀ i, ∃ e : Fin n → Fin N, Set.BijOn e (↑U) (↑(W i)) ∧
        ∀ x ∈ U, ∀ y ∈ U, A x y ↔ R (e x) (e y)
