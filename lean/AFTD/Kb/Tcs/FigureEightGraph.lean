import AFTD.Prelude

/-!
# figure_eight_graph

Topic: graphs   Node: c00e41289bd5

Provenance: formalization of a published result. Source: scout/2612-24884-graph-operations-preserving-property-p.md:581

The figure-eight graph $\infty(p, q)$ on vertex set $\mathrm{Fin}(p + q - 1)$, obtained by identifying vertex $0$ of the cycle $C_p$ on vertices $\{0, \ldots, p - 1\}$ with vertex $0$ of the cycle $C_q$ on vertices $\{0, p, p + 1, \ldots, p + q - 2\}$.
-/

/-- The figure-eight graph on Fin (p + q - 1) identifying vertex 0 of C_p and C_q. -/
def figure_eight_graph (p q : ℕ) : SimpleGraph (Fin (p + q - 1)) := SimpleGraph.fromRel (fun u v =>
    (u.val < p ∧ v.val < p ∧ ((u.val + 1) % p = v.val ∨ (v.val + 1) % p = u.val)) ∨
    (u.val = 0 ∧ (v.val = p ∨ v.val = p + q - 2)) ∨
    (v.val = 0 ∧ (u.val = p ∨ u.val = p + q - 2)) ∨
    (p ≤ u.val ∧ p ≤ v.val ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)))
