import AFTD.Prelude

/-!
# is_indep_exact_cover

Topic: graphs   Node: eb5055f46068

Provenance: formalization of a published result. Source: arXiv:2612.19418 Section 1

An independent exact $r$-cover of a graph $G$ is an independent set of vertices $S$ such that every vertex outside $S$ has exactly $r$ neighbors in $S$.
-/

/-- An independent set S in G where every vertex outside S has exactly r neighbors in S. -/
def is_indep_exact_cover {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop := G.IsIndepSet S ∧ ∀ y ∉ S, Nat.card {x : V // x ∈ S ∧ G.Adj y x} = r
