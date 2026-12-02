import AFTD.Prelude

/-!
# hamming_product_rips_faces

Topic: combinatorics   Node: 50a16d4ef29f

Provenance: original. Related work: Lew, Collapsibility of simplicial complexes of hypergraphs, Theorems 5.3 and 5.4, https://arxiv.org/pdf/1810.11802; Gao and Zhao, Theorem 2.2, https://arxiv.org/html/2607.17261v1; AFTD OP-1858.

For any natural dimension n, vector q of n natural coordinate alphabet sizes, and natural scale r, this is the finite family of all subsets F of the product of the coordinate alphabets Fin(q i) for which every pair of words in F has Hamming distance at most r, including the empty face.
-/

def hamming_product_rips_faces {n : ℕ} (q : Fin n → ℕ) (r : ℕ) : Finset (Finset ((i : Fin n) → Fin (q i))) := (Finset.univ : Finset ((i : Fin n) → Fin (q i))).powerset.filter (fun F => ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ r)
