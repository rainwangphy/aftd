import AFTD.Prelude
import AFTD.Kb.Tcs.LinearArrangementCost

/-!
# max_linear_arrangement

Topic: np_completeness   Node: cb4dbf189841

Provenance: formalization of a published result. Source: arXiv:2612.51032, Section I

The maximum linear arrangement value $M(G) = \max_p D_G(p)$ of a finite simple graph $G$, taken over all vertex orderings $p : V \simeq \mathrm{Fin}(|V|)$.
-/

/-- The maximum linear arrangement value over all permutations of vertices. -/
def max_linear_arrangement {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := Finset.sup Finset.univ (fun p : V ≃ Fin (Fintype.card V) => linear_arrangement_cost G p)
