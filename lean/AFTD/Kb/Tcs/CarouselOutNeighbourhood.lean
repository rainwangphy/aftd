import AFTD.Prelude

/-!
# carousel_out_neighbourhood

Topic: graphs   Node: ccbbfe155e4d

Provenance: formalization of a published result. Source: arXiv:2612.30319, Section 1

For a natural number k and a vertex v in ZMod (2 * k + 1), the out-neighbourhood carousel_out_neighbourhood k v in the carousel tournament is the finset of vertices v + j for j from 1 to k.
-/

/-- The out-neighbourhood of a vertex v in the carousel tournament R_{2k+1}: the set {v + 1, ..., v + k}. -/
def carousel_out_neighbourhood (k : ℕ) (v : ZMod (2 * k + 1)) : Finset (ZMod (2 * k + 1)) := Finset.image (fun j : ℕ => v + (j : ZMod (2 * k + 1))) (Finset.Icc 1 k)
