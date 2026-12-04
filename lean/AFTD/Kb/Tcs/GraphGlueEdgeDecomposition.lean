import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueRightVertex

/-!
# graph_glue_edge_decomposition

Topic: graphs   Node: 589f966236eb

Provenance: helper lemma. One-root graph gluing edge decomposition toward arXiv:2612.00029, Conjecture 1.

Each edge of a one-root gluing is the image of an edge of one of the two factor graphs.
-/

private theorem glue_left_adj {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (u v : V) :
    (graph_glue_at_root H K x r).Adj (Sum.inl u) (Sum.inl v) ↔ H.Adj u v := by
  simp [graph_glue_at_root,SimpleGraph.fromRel_adj,H.adj_comm]
  intro h
  exact H.ne_of_adj h

private theorem glue_right_adj {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W) (u v : W) :
    (graph_glue_at_root H K x r).Adj (graph_glue_right_vertex x r u)
      (graph_glue_right_vertex x r v) ↔ K.Adj u v := by
  by_cases hu : u=r <;> by_cases hv : v=r
  · subst u; subst v
    simp [graph_glue_right_vertex]
  · subst u
    simp [graph_glue_right_vertex,hv,graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm]
  · subst v
    simp [graph_glue_right_vertex,hu,graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm]
  · simp [graph_glue_right_vertex,hu,hv,graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm]
    intro h
    exact K.ne_of_adj h

theorem graph_glue_edge_decomposition {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (u v : V ⊕ {w : W // w ≠ r}) :
    (graph_glue_at_root H K x r).Adj u v ↔
      (∃ a b : V, u=Sum.inl a ∧ v=Sum.inl b ∧ H.Adj a b) ∨
      (∃ a b : W, u=graph_glue_right_vertex x r a ∧
        v=graph_glue_right_vertex x r b ∧ K.Adj a b) := by
  classical
  constructor
  · intro h
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        exact Or.inl ⟨u,v,rfl,rfl,(glue_left_adj H K x r u v).mp h⟩
      | inr v =>
        have h' : u=x ∧ K.Adj r v.val := by
          simpa [graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm] using h
        rcases h' with ⟨rfl,h'⟩
        exact Or.inr ⟨r,v.val,by simp [graph_glue_right_vertex],
          by simp [graph_glue_right_vertex,v.property],h'⟩
    | inr u =>
      cases v with
      | inl v =>
        have h' : v=x ∧ K.Adj u.val r := by
          simpa [graph_glue_at_root,SimpleGraph.fromRel_adj,K.adj_comm] using h
        rcases h' with ⟨rfl,h'⟩
        exact Or.inr ⟨u.val,r,by simp [graph_glue_right_vertex,u.property],
          by simp [graph_glue_right_vertex],h'⟩
      | inr v =>
        have hu : graph_glue_right_vertex x r u.val=Sum.inr u := by
          simp [graph_glue_right_vertex,u.property]
        have hv : graph_glue_right_vertex x r v.val=Sum.inr v := by
          simp [graph_glue_right_vertex,v.property]
        exact Or.inr ⟨u.val,v.val,hu.symm,hv.symm,
          (glue_right_adj H K x r u.val v.val).mp (by simpa [hu,hv] using h)⟩
  · rintro (⟨a,b,rfl,rfl,h⟩ | ⟨a,b,rfl,rfl,h⟩)
    · exact (glue_left_adj H K x r a b).mpr h
    · exact (glue_right_adj H K x r a b).mpr h
