import AFTD.Prelude

/-!
# bonsai_two_vertex_side

Topic: combinatorics   Node: 2a0a4f9d39b0

Provenance: helper lemma. OP-3598, residual configuration after the comparison of size-three rows. Experiments 65688, 65697 and 65702.

There are three distinct vertices r,u,v outside the inclusive subtree at b, which contains all other vertices. Vertex r is the root, v is a leaf, and u has just itself and, if linked holds, v as descendants.
-/

def bonsai_two_vertex_side {n : ℕ} (A : Fin n → Fin n → Prop) (linked : Prop) : Prop := ∃ r b u v : Fin n,
    r ≠ u ∧ r ≠ v ∧ u ≠ v ∧
    (∀ t, A r t) ∧
    (∀ t, A b t ↔ t ≠ r ∧ t ≠ u ∧ t ≠ v) ∧
    (∀ t, A u t ↔ t = u ∨ (linked ∧ t = v)) ∧
    (∀ t, A v t ↔ t = v)
