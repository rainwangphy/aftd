import AFTD.Prelude

/-!
# cube_rips_faces

Topic: combinatorics   Node: a91e29a779ec

Provenance: formalization of a published result. Source: Samir Shukla, On Vietoris–Rips complexes (with scale 3) of hypercube graphs, SIAM J. Discrete Math., https://doi.org/10.1137/22M1481440. S. Selvaraja, arXiv:2611.20820v1, Conjecture 1.1 and §2.2(b).

For natural numbers n and r, return the finite family of all subsets F of the binary words Fin n → Bool such that the Hamming distance between every two members of F is at most r. This includes the empty face.
-/

def cube_rips_faces (n r : ℕ) : Finset (Finset (Fin n → Bool)) := ((Finset.univ : Finset (Fin n → Bool)).powerset).filter
    (fun F => ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ r)
