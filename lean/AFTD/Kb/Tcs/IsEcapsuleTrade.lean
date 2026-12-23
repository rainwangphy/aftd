import AFTD.Prelude
import AFTD.Kb.Tcs.EcapsuleVertexSet

/-!
# is_ecapsule_trade

Topic: combinatorics   Node: 080c2dba52f9

Provenance: helper lemma. step towards op_4225_capsule_trade_even_lower_bound

An e-capsule trade in Q_N is a pair (X, Y) of nonempty disjoint finite collections of 2-element centre pairs of even vertices at distance 2, such that the capsule vertex sets within X are pairwise disjoint, likewise within Y, and the unions of the vertex sets in X and Y coincide.
-/

/-- Definition 5 of the paper: an e-trade in Q_N. -/
def is_ecapsule_trade (N : ℕ) (X Y : Finset (Finset (Fin N → ZMod 2))) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧
  (∀ P ∈ X, ∃ a b : Fin N → ZMod 2, P = {a, b} ∧ hammingDist a b = 2 ∧
      (∑ i : Fin N, a i) = 0 ∧ (∑ i : Fin N, b i) = 0) ∧
  (∀ P ∈ Y, ∃ a b : Fin N → ZMod 2, P = {a, b} ∧ hammingDist a b = 2 ∧
      (∑ i : Fin N, a i) = 0 ∧ (∑ i : Fin N, b i) = 0) ∧
  (∀ P ∈ X, ∀ Q ∈ X, P ≠ Q → Disjoint (ecapsule_vertex_set N P) (ecapsule_vertex_set N Q)) ∧
  (∀ P ∈ Y, ∀ Q ∈ Y, P ≠ Q → Disjoint (ecapsule_vertex_set N P) (ecapsule_vertex_set N Q)) ∧
  X.biUnion (ecapsule_vertex_set N) = Y.biUnion (ecapsule_vertex_set N)
