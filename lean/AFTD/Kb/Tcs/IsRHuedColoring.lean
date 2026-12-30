import AFTD.Prelude

/-!
# is_r_hued_coloring

Topic: graphs   Node: 5901ca088d31

Provenance: formalization of a published result. Source: arXiv:2612.46373, Section 1

A proper k-coloring c of a finite simple graph G is an r-hued coloring (or (k,r)-coloring) if for every vertex v in V(G), the number of distinct colors assigned to the open neighborhood of v is at least min(d_G(v), r).
-/

/-- A proper k-coloring of G is an r-hued coloring if each vertex v sees at least min(d(v), r) colors on its neighborhood. -/
def is_r_hued_coloring {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) {k : ℕ} (c : G.Coloring (Fin k)) : Prop := ∀ v : V, min (G.degree v) r ≤ ((G.neighborFinset v).image c).card
