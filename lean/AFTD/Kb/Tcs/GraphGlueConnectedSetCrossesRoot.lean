import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueAtRoot

/-!
# graph_glue_connected_set_crosses_root

Topic: graphs   Node: 94f9fe28bd3c

Provenance: helper lemma. Connectivity structure of a one-root graph gluing, for arXiv:2612.00029, Conjecture 1.

A connected induced set that meets both sides of a one-root graph gluing contains the common root.
-/

private theorem ggrcross_graph_walk_stays_in_closed_region
    {V : Type*} (G : SimpleGraph V) (A : V → Prop)
    (closed : ∀ u v, G.Adj u v → A u → A v) :
    ∀ {u v : V} (p : G.Walk u v), A u → A v := by
  intro u v p
  induction p with
  | nil => exact id
  | @cons u v w huv p ih =>
      intro hu
      exact ih (closed u v huv hu)

theorem graph_glue_connected_set_crosses_root
    {V W : Type*} [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r : W)
    (S : Set (V ⊕ {w : W // w ≠ r}))
    (hS : ((graph_glue_at_root H K x r).induce S).Connected)
    (u : V) (v : {w : W // w ≠ r})
    (hu : Sum.inl u ∈ S) (hv : Sum.inr v ∈ S) : Sum.inl x ∈ S := by
  by_contra hx
  let A : S → Prop := fun z => ∃ a : V, z.val=Sum.inl a
  have hclosed : ∀ a b : S, ((graph_glue_at_root H K x r).induce S).Adj a b → A a → A b := by
    intro a b hab ha
    obtain ⟨aa, haa⟩ := ha
    change (graph_glue_at_root H K x r).Adj a.val b.val at hab
    cases hb : b.val with
    | inl bb => exact ⟨bb,hb⟩
    | inr bb =>
      rw [haa,hb] at hab
      simp [graph_glue_at_root, SimpleGraph.fromRel_adj] at hab
      have heq : aa=x := by
        rcases hab with h | h
        · exact h.1
        · exact h.1
      have : Sum.inl x ∈ S := by
        have hm := a.property
        rw [haa,heq] at hm
        exact hm
      exact (hx this).elim
  obtain ⟨p⟩ := hS.preconnected ⟨Sum.inl u, hu⟩ ⟨Sum.inr v, hv⟩
  have hh := ggrcross_graph_walk_stays_in_closed_region _ A hclosed p ⟨u,rfl⟩
  simp [A] at hh
