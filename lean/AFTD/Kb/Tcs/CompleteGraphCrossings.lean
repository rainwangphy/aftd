import AFTD.Prelude

/-!
# complete_graph_crossings

Topic: graphs   Node: 10949a2f8e22

Provenance: formalization of a published result. Source: arXiv:2612.44632

Given natural numbers n and k and an edge-to-page assignment f : Fin n → Fin n → Fin k, complete_graph_crossings n k f is the number of 4-tuples (a, b, c, d) of vertices in Fin n such that a < b, b < c, c < d, and f a c = f b d.
-/

/-- The number of crossings in a k-page book drawing of K_n given by an assignment f : Fin n → Fin n → Fin k. -/
def complete_graph_crossings (n k : ℕ) (f : Fin n → Fin n → Fin k) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter fun ⟨a, b, c, d⟩ =>
    a < b ∧ b < c ∧ c < d ∧ f a c = f b d).card
