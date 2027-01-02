import AFTD.Prelude
import AFTD.Kb.Tcs.StLockedComponentGain
import AFTD.Kb.Tcs.StLockedPathUnique

/-!
# st_relabel_gain

Topic: graphs   Node: 9c3fdf641561

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

In a finite graph let P be a simple path of length at least two between distinct x and y. An injection f fixes x,y and sends path edges to graph edges. Let D be a symmetric relation missing xy, disjoint from the path edges and mapped by f to graph edges. Each D chord on P has an endpoint whose path neighbors have no D chord, and every D-closed set avoiding x,y meets P evenly. Then there is a longer simple path between x,y.
-/

open SimpleGraph SimpleGraph.Walk

theorem st_relabel_gain {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath) (long : 2 ≤ P.length)
    (f : V → V) (inj : Function.Injective f) (fx : f x = x) (fy : f y = y)
    (spine : ∀ ⦃u v⦄, P.toSubgraph.Adj u v → G.Adj (f u) (f v))
    (D : V → V → Prop) (sym : ∀ ⦃u v⦄, D u v → D v u)
    (off : ∀ ⦃u v⦄, D u v → G.Adj (f u) (f v) ∧ ¬ P.toSubgraph.Adj u v)
    (ends : ¬ D x y)
    (locked : ∀ u ∈ P.support, ∀ v ∈ P.support, D u v →
      STPin.Locked P D u ∨ STPin.Locked P D v)
    (cut : ∀ A : Set V, x ∉ A → y ∉ A → (∀ u ∈ A, ∀ v, D u v → v ∈ A) →
      Even {u | u ∈ A ∧ u ∈ P.support}.ncard) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length := by
  let H := G.comap f
  have sub : ∀ e ∈ P.edges, e ∈ H.edgeSet := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro h
      exact spine ((P.adj_toSubgraph_iff_mem_edges).mpr h)
  let W := P.transfer H sub
  have same : W.support = P.support := by simp [W]
  have len : W.length = P.length := by simp [W]
  have adj (a b) : W.toSubgraph.Adj a b ↔ P.toSubgraph.Adj a b := by
    rw [adj_toSubgraph_iff_mem_edges,adj_toSubgraph_iff_mem_edges]
    simp [W]
  have ok : STPin.Allowed W D := by
    refine ⟨sym,fun a b h => ⟨(off h).1,mt (adj a b).mp (off h).2⟩,ends,?_⟩
    simpa only [STPin.Locked,same,adj] using locked
  have path : W.IsPath := by rw [isPath_def,same]; exact hp.support_nodup
  obtain ⟨Q,hq,lq,_⟩ := st_locked_component_gain xy W path (by rwa [len]) D ok
    (by simpa only [same] using cut)
  let g : H →g G := ⟨f,fun {_ _} h => h⟩
  have iq : (Q.map g).IsPath := by
    rw [isPath_def,SimpleGraph.Walk.support_map,List.nodup_map_iff (show Function.Injective g from inj)]
    exact hq.support_nodup
  refine ⟨(Q.map g).copy fx fy,?_,?_⟩
  · rw [isPath_copy]
    exact iq
  · simpa [len] using lq
