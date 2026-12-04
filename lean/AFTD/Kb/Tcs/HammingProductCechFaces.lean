import AFTD.Prelude

/-!
# hamming_product_cech_faces

Topic: combinatorics   Node: 6880137ccc1a

Provenance: formalization of a published result. Source: Adams, Shukla and Singh, Čech complexes of hypercube graphs, Lemma 2.2 on the generators for a finite simple graph, applied to Cartesian products of complete graphs, https://arxiv.org/pdf/2212.05871.

For n a natural number, natural coordinate alphabet sizes q indexed by Fin n, and natural scale s, the graph Čech face family on the Hamming product consists of the finite sets F of product words for which two product words u and v exist at Hamming distance at most s modulo two, and every x in F has Hamming distance at most floor(s/2) from u or from v. The sole condition for F to belong is the existence of such centers, including when F is empty.
-/

def hamming_product_cech_faces {n : ℕ} (q : Fin n → ℕ) (s : ℕ) : Finset (Finset ((i : Fin n) → Fin (q i))) := (Finset.univ : Finset ((i : Fin n) → Fin (q i))).powerset.filter (fun F =>
    ∃ u v : (i : Fin n) → Fin (q i), hammingDist u v ≤ s % 2 ∧
      ∀ x ∈ F, hammingDist u x ≤ s / 2 ∨ hammingDist v x ≤ s / 2)
