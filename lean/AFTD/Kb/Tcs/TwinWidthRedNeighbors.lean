import AFTD.Prelude

/-!
# twin_width_red_neighbors

Topic: algorithms   Node: 0209793f1c41

Provenance: helper lemma. OP-3915, arXiv:2612.27179, Open Question 10 and Definition 1. Mixed pairs of parts in the partition convention for twin-width.

For a graph G on Fin n, a map p labeling parts by elements of Fin n, and a label a, return the set of labels b distinct from a such that between the two fibers of p there is both an edge and a nonedge. Unused labels have no red neighbors.
-/

/-- For a graph G on Fin n, a map p labeling parts by elements of Fin n, and a label a, return the set of labels b distinct from a such that between the two fibers of p there is both an edge and a nonedge. Unused labels have no red neighbors. -/
noncomputable def twin_width_red_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n → Fin n) (a : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun b => b ≠ a ∧
    (∃ x y, p x = a ∧ p y = b ∧ G.Adj x y) ∧
     ∃ x y, p x = a ∧ p y = b ∧ ¬G.Adj x y
