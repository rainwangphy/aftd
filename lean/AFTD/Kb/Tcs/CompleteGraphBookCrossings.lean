import AFTD.Prelude

/-!
# complete_graph_book_crossings

Topic: graphs   Node: 8a90e13a6bf6

Provenance: formalization of a published result. Source: arXiv:2612.44632 Section 1.1

The number of crossings in a k-page book drawing D of the complete graph K_n, defined as the number of 4-tuples of vertices a < b < c < d whose alternating edges ac and bd lie on the same page.
-/

/-- Number of crossings in a k-page book drawing of K_n, defined by alternating 4-tuples on the same page. -/
def complete_graph_book_crossings {n k : ℕ} (D : Sym2 (Fin n) → Fin k) : ℕ :=
  Finset.card (Finset.filter (fun (p : Fin n × Fin n × Fin n × Fin n) =>
    let (a, b, c, d) := p
    a < b ∧ b < c ∧ c < d ∧ D s(a, c) = D s(b, d))
    Finset.univ)
