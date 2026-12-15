import AFTD.Prelude

/-!
# is_bonsai_ancestor_order

Topic: combinatorics   Node: 4ef4c541573c

Provenance: formalization of a published result. Source: Adrián Lillo and Mercedes Rosas, Record partitions determine rooted forests: a Hopf-algebraic approach, arXiv:2612.18870, Conjecture 6.9 in the equivalent hook formulation of Corollary 7.7 and Remark 7.8. Trees are represented by their inclusive ancestor orders. https://arxiv.org/pdf/2612.18870

For any natural n, the predicate on a relation A on Fin n that it is reflexive, antisymmetric and transitive, has a least element r with A r x for every x, and for any x and y both related by A to z either A x y or A y x holds. This represents inclusive ancestry in a rooted tree.
-/

def is_bonsai_ancestor_order {n : ℕ} (A : Fin n → Fin n → Prop) : Prop :=
  (∀ x, A x x) ∧ (∀ x y, A x y → A y x → x = y) ∧
  (∀ x y z, A x y → A y z → A x z) ∧ (∃ r, ∀ x, A r x) ∧
  ∀ x y z, A x z → A y z → A x y ∨ A y x
