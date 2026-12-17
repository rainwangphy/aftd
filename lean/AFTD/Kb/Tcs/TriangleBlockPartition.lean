import AFTD.Prelude

/-!
# triangle_block_partition

Topic: graphs   Node: 33781065e2fd

Provenance: helper lemma. step towards nonprime_matrix_product_graphs_asymptotic_triangle_count

A triple-block partition of a graph G on Fin (3*m) is an ordered partition of the vertex set into m blocks of size 3, each block independent in G, such that for every ordered pair (i,j) of distinct blocks every vertex of block i has either 0 or exactly 2 neighbours in block j.
-/

open scoped Classical in
/-- A graph on Fin (3*m) together with an ordered partition into m independent triples, where every vertex of one block meets any other block in 0 or 2 vertices. -/
def triangle_block_partition {m : ℕ} (G : SimpleGraph (Fin (3 * m)))
    (b : Fin m → Finset (Fin (3 * m))) : Prop := (∀ i, (b i).card = 3) ∧
  (∀ i j, i ≠ j → Disjoint (b i) (b j)) ∧
  (∀ v, ∃ i, v ∈ b i) ∧
  (∀ i, ∀ u ∈ b i, ∀ v ∈ b i, ¬ G.Adj u v) ∧
  (∀ i j, i ≠ j →
    (∀ u ∈ b i, (Finset.filter (fun v => G.Adj u v) (b j)).card = 0) ∨
    (∀ u ∈ b i, (Finset.filter (fun v => G.Adj u v) (b j)).card = 2))
