import AFTD.Prelude

/-!
# linear_arrangement_cost

Topic: np_completeness   Node: 7791303cda34

Provenance: formalization of a published result. Source: arXiv:2612.51032, Section I

The linear arrangement cost (total edge length) $D_G(p) = \sum_{\{u,v\} \in E} |p(u) - p(v)|$ of a bijection $p : V \simeq \mathrm{Fin}(|V|)$ on a finite simple graph $G$.
-/

/-- The linear arrangement cost (total edge length) of a vertex bijection on a graph. -/
def linear_arrangement_cost {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V ≃ Fin (Fintype.card V)) : ℕ := ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => (p u - p v : ℤ).natAbs, fun u v => by
    dsimp; rw [← Int.natAbs_neg, neg_sub]⟩ e
