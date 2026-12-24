import AFTD.Prelude

/-!
# token_sliding_instance_code

Topic: graphs   Node: aaea0ad810fb

Provenance: formalization of a published result. Source: arXiv:2612.35252, Section 6, Open Problem 1

Bit-string encoding of a Token Sliding instance on a graph with n vertices: n in unary followed by false, the flattened n-by-n adjacency matrix of G, the characteristic vector of the start independent set Is, and the characteristic vector of the target independent set It.
-/

/-- Bit-string encoding of a Token Sliding instance (G, Is, It) on n vertices. -/
def token_sliding_instance_code (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (Is It : Finset (Fin n)) : List Bool := List.replicate n true ++ [false] ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => decide (G.Adj i j))) ++
    (List.finRange n).map (fun i => decide (i ∈ Is)) ++
    (List.finRange n).map (fun i => decide (i ∈ It))
