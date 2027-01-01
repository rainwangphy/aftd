import AFTD.Prelude

/-!
# single_page_crossings

Topic: graphs   Node: 0172c3632329

Provenance: formalization of a published result. Source: arXiv:2612.44632 Section 1.1 and Section 1.2

For a natural number n and a simple graph G on Fin n with decidable adjacency, single_page_crossings n G is the number of 4-tuples (a, b, c, d) of vertices in Fin n with a < b < c < d such that both ac and bd are edges of G.
-/

/-- The number of crossings of a simple graph G on Fin n drawn on a single page with vertices in linear spine order. -/
def single_page_crossings (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n × Fin n × Fin n)).filter fun ⟨a, b, c, d⟩ =>
    a < b ∧ b < c ∧ c < d ∧ G.Adj a c ∧ G.Adj b d).card
