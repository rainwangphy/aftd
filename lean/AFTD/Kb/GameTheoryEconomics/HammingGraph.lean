import AFTD.Prelude

/-!
# hamming_graph

Topic: combinatorial_games   Node: 08c7f6171242

Provenance: helper lemma. step towards op_4421_minimum_order_problem

The Hamming graph H(q,d) on the vertex set of all d-tuples over Fin q: two tuples are adjacent iff they differ in exactly one coordinate (Hamming distance 1).
-/

/-- The d-dimensional Hamming graph over the alphabet Fin q: adjacency is Hamming distance one. -/
noncomputable def hamming_graph (d q : ℕ) : SimpleGraph (Fin d → Fin q) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rw [hammingDist_comm]; exact h⟩
  loopless := ⟨fun x h => by simp [hammingDist_self] at h⟩
