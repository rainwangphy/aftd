import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsStarForest

/-!
# starGraph_is_star_forest

Topic: graphs   Node: 6c6524068551

Provenance: helper lemma. arXiv:2612.50482

For every vertex r, the star graph centered at r is a star forest.
-/

/-- Every star graph is a star forest. -/
theorem starGraph_is_star_forest {V : Type*} (r : V) :
    simple_graph_is_star_forest (SimpleGraph.starGraph r) := by
  refine ⟨SimpleGraph.isAcyclic_starGraph r, ?_⟩
  rintro ⟨u, v, p, hp, hlen⟩
  cases p with
  | nil => simp at hlen
  | cons h1 p1 =>
    cases p1 with
    | nil => simp at hlen
    | cons h2 p2 =>
      cases p2 with
      | nil => simp at hlen
      | cons h3 p3 =>
        cases p3 with
        | nil =>
          have sn := hp.support_nodup
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
            List.mem_cons, List.not_mem_nil, not_or] at sn
          rw [SimpleGraph.starGraph_adj] at h1 h2 h3
          rcases h1 with ⟨-, h1 | h1⟩ <;> rcases h2 with ⟨-, h2 | h2⟩ <;> rcases h3 with ⟨-, h3 | h3⟩
          all_goals aesop
        | cons h4 p4 => simp at hlen
