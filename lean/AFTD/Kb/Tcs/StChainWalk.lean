import AFTD.Prelude

/-!
# st_chain_walk

Topic: graphs   Node: 666df2acd9c7

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md.

A simple list from x to y following a symmetric subrelation R of adjacency gives a graph path with that support whose entire edge set follows R.
-/

open SimpleGraph SimpleGraph.Walk

theorem st_chain_walk {V : Type*} {G : SimpleGraph V} {x y : V}
    (l : List V) (nd : l.Nodup) (hd : l.headD y = x) (last : l.getLast? = some y)
    (R : V → V → Prop) (sym : ∀ ⦃a b⦄, R a b → R b a)
    (sub : ∀ ⦃a b⦄, R a b → G.Adj a b) (ch : l.IsChain R) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ Q.support = l ∧
      ∀ ⦃a b⦄, Q.toSubgraph.Adj a b → R a b := by
  induction l generalizing x with
  | nil => simp at last
  | cons a l ih =>
    have ax : a = x := hd
    subst a
    cases l with
    | nil =>
      have xy : x = y := by simpa using last
      subst y
      refine ⟨.nil, IsPath.nil, rfl, ?_⟩
      intro a b h
      simp at h
    | cons b l =>
      obtain ⟨fresh, tailnd⟩ := List.nodup_cons.mp nd
      obtain ⟨first, tailch⟩ := List.isChain_cons_cons.mp ch
      rw [List.getLast?_cons_cons] at last
      obtain ⟨Q, hp, support, edges⟩ := ih (x := b) tailnd rfl last tailch
      refine ⟨Q.cons (sub first), hp.cons (by rwa [support]), ?_, ?_⟩
      · rw [support_cons, support]
      · intro c d h
        change (G.subgraphOfAdj (sub first) ⊔ Q.toSubgraph).Adj c d at h
        rcases Subgraph.sup_adj.mp h with head | tail
        · simp only [subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk] at head
          rcases head with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact first
          · exact sym first
        · exact edges tail
