import AFTD.Prelude

/-!
# degree_monotone_path_order_le

Topic: graphs   Node: 891ae65b16d9

Provenance: formalization of a published result. Source: arXiv:2612.16388 Section 1, lines 160-163

A finite simple graph $G$ has degree-monotone path order at most $r$ (denoted $\\mathrm{mp}(G) \\le r$) if every degree-monotone path in $G$ has at most $r$ vertices (order at most $r$, i.e., length at most $r-1$).
-/

/-- A graph has degree-monotone path order at most r if every degree-monotone path has order at most r. -/
def degree_monotone_path_order_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) : Prop := ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath →
    ((p.support.map (G.degree ·)).Pairwise (· ≤ ·) ∨
     (p.support.map (G.degree ·)).Pairwise (· ≥ ·)) →
    p.length + 1 ≤ r
