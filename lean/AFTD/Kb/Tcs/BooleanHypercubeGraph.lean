import AFTD.Prelude

/-!
# boolean_hypercube_graph

Topic: graphs   Node: 1c77692d2549

Provenance: formalization of a published result. Source: arXiv:2612.43876 Sec. 2

The Boolean hypercube graph of dimension d is the simple graph on vertices Fin d → Bool with adjacency when the Hamming distance is 1.
-/

/-- The d-dimensional Boolean hypercube graph Q_d on vertex set Fin d → Bool, with adjacency when Hamming distance is 1. -/
def boolean_hypercube_graph (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun a b h => by rw [hammingDist_comm]; exact h⟩
  loopless := ⟨fun a h => by
    have h0 : hammingDist a a = 0 := hammingDist_self a
    omega⟩
