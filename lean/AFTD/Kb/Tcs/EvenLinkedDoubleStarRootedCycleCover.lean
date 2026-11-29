import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Support

/-!
# even_linked_double_star_rooted_cycle_cover

Topic: combinatorics   Node: 2f029dd2e1a9

Provenance: helper lemma. https://arxiv.org/abs/2611.19632; structural lemma for OP-1853.

Given a simple cycle and any vertex in its connected component, some simple path from that vertex contains every vertex of the cycle.
-/

open SimpleGraph Classical
open scoped BigOperators

private theorem ds1310_rooted_cycle_cover_cyc_at {V : Type*} {G : SimpleGraph V} {v : V} (c : G.Walk v v)
    (hc : c.IsCycle) (x : V) (hx : x ∈ c.support) :
    ∃ y, ∃ P : G.Walk x y, P.IsPath ∧ P.length+1=c.length ∧ ∀ z, z ∈ P.support ↔ z ∈ c.support := by
  classical
  let Q := c.rotate x hx
  have hq : Q.IsCycle := hc.rotate hx
  refine ⟨_,Q.dropLast,hq.isPath_dropLast,?_,fun z => ?_⟩
  · simpa [Q] using Walk.length_dropLast_add_one hq.not_nil
  · have he := Q.support_dropLast_concat hq.not_nil
    have hxQ : x ∈ Q.dropLast.support := Q.dropLast.start_mem_support
    have hh : z ∈ Q.support ↔ z ∈ Q.dropLast.support := by
      rw [←he]; simp only [List.mem_append,List.mem_singleton]
      exact ⟨fun h => h.elim id (fun h => h ▸ hxQ),Or.inl⟩
    exact hh.symm.trans (c.mem_support_rotate_iff x hx)

private theorem ds1310_rooted_cycle_cover_to_cycle {V : Type*} {G : SimpleGraph V} {v : V} (c : G.Walk v v)
    (hc : c.IsCycle) {s z : V} (P : G.Walk s z) (hp : P.IsPath) (hz : z ∈ c.support) :
    ∃ y, ∃ Q : G.Walk s y, Q.IsPath ∧ c.support ⊆ Q.support ∧
      ∀ w ∈ Q.support, w ∈ P.support ∨ w ∈ c.support := by
  induction P with
  | nil =>
    obtain ⟨y,Q,hQ,_,hh⟩ := ds1310_rooted_cycle_cover_cyc_at c hc _ hz
    exact ⟨y,Q,hQ,fun _ h => (hh _).2 h,fun _ h => Or.inr ((hh _).1 h)⟩
  | @cons u z w h P ih =>
    by_cases hu : u ∈ c.support
    · obtain ⟨y,Q,hQ,_,hh⟩ := ds1310_rooted_cycle_cover_cyc_at c hc _ hu
      exact ⟨y,Q,hQ,fun _ h => (hh _).2 h,fun _ h => Or.inr ((hh _).1 h)⟩
    · obtain ⟨ht,hn⟩ := (Walk.cons_isPath_iff _ _).mp hp
      obtain ⟨y,Q,hQ,hsub,hall⟩ := ih ht hz
      have hnot : u ∉ Q.support := fun h => (hall u h).elim hn hu
      refine ⟨y,Q.cons h,hQ.cons hnot,fun x hx => List.mem_cons_of_mem _ (hsub hx),?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact Or.inl (List.mem_cons_self ..)
      · exact (hall b hb).imp (List.mem_cons_of_mem _) id

theorem even_linked_double_star_rooted_cycle_cover {V : Type*} {G : SimpleGraph V}
    {s v : V} (h : G.Reachable s v) (c : G.Walk v v) (hc : c.IsCycle) :
    ∃ y, ∃ P : G.Walk s y, P.IsPath ∧ c.support ⊆ P.support := by
  obtain ⟨P,hP⟩ := h.exists_isPath
  obtain ⟨y,Q,hq,hh,_⟩ := ds1310_rooted_cycle_cover_to_cycle c hc P hP c.start_mem_support
  exact ⟨y,Q,hq,hh⟩
