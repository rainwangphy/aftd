import AFTD.Prelude
import AFTD.Kb.Tcs.AlgebraicBipartiteGraph

/-!
# algebraic_bipartite_graph_is_bipartite

Topic: graphs   Node: 4797dded9073

Provenance: helper lemma. arXiv:2611.32201

For any natural number $k$ and commutative ring $R$, the algebraic bipartite graph $\Lambda_{k, R}$ is bipartite, having a proper 2-coloring.
-/

/-- The algebraic bipartite graph Lambda_{k, R} is bipartite (2-colorable). -/
theorem algebraic_bipartite_graph_is_bipartite (k : ℕ) (R : Type*) [CommRing R] :
    (algebraic_bipartite_graph k R).Colorable 2 := by
  refine ⟨SimpleGraph.Coloring.mk (fun x => match x with
    | Sum.inl _ => (0 : Fin 2)
    | Sum.inr _ => (1 : Fin 2)) ?_⟩
  intro v w h
  cases v with
  | inl l =>
    cases w with
    | inl l' => exact absurd h (by simp [algebraic_bipartite_graph])
    | inr r => simp
  | inr r =>
    cases w with
    | inl l => simp
    | inr r' => exact absurd h (by simp [algebraic_bipartite_graph])
