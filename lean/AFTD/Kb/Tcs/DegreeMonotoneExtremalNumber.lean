import AFTD.Prelude

/-!
# degree_monotone_extremal_number

Topic: graphs   Node: 5c4b11982259

Provenance: formalization of a published result. Source: arXiv:2612.16388 Section 1, line 163

The degree-monotone path extremal number $g(n, r+1)$ is the maximum number of edges in a simple graph on $n$ vertices containing no degree-monotone path of order $r+1$ (that is, having $\\mathrm{mp}(G) \\le r$).
-/

/-- The extremal number g(n, r+1) is the maximum number of edges in a graph on n vertices with mp(G) <= r. -/
noncomputable def degree_monotone_extremal_number (n r : ℕ) : ℕ := sSup { m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
    (∀ ⦃u v : Fin n⦄ (p : G.Walk u v), p.IsPath →
      ((p.support.map (G.degree ·)).Pairwise (· ≤ ·) ∨
       (p.support.map (G.degree ·)).Pairwise (· ≥ ·)) →
      p.length + 1 ≤ r) ∧
    G.edgeFinset.card = m }
