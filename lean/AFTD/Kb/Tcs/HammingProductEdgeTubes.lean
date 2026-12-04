import AFTD.Prelude

/-!
# hamming_product_edge_tubes

Topic: combinatorics   Node: fe1e71210372

Provenance: helper lemma. step towards hamming_product_odd_cech_collapsibility_bounds

The family of edge tubes of radius k in the Hamming product of Fin (q i): the union of radius-k Hamming balls around pairs of adjacent or equal centers.
-/

/-- The family of edge tubes of radius k in the Hamming product of Fin (q i): the union of radius-k Hamming balls around pairs of adjacent or equal centers. -/
def hamming_product_edge_tubes {n : ℕ} (q : Fin n → ℕ) (k : ℕ) :
    Finset (Finset ((i : Fin n) → Fin (q i))) := (Finset.univ.filter (fun (p : ((i : Fin n) → Fin (q i)) × ((i : Fin n) → Fin (q i))) =>
    hammingDist p.1 p.2 ≤ 1)).image
      (fun p => Finset.univ.filter (fun x => hammingDist p.1 x ≤ k ∨ hammingDist p.2 x ≤ k))
