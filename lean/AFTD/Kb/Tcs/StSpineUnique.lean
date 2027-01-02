import AFTD.Prelude

/-!
# st_spine_unique

Topic: graphs   Node: b44d0b041416

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4.

For a simple path P from x to y in a simple graph, a list of distinct vertices from x to y following only edges of P is the support of P in order.
-/

open SimpleGraph

theorem st_spine_unique {V : Type*} {G : SimpleGraph V} {x y : V}
    (P : G.Walk x y) (hp : P.IsPath) (l : List V) (nd : l.Nodup)
    (ch : l.IsChain P.toSubgraph.Adj) (hd : l.head? = some x)
    (last : l.getLast? = some y) : l = P.support := by
  induction P generalizing l with
  | @nil x =>
    cases l with
    | nil => simp at hd
    | cons a l =>
      have ha : a = x := by simpa using hd
      subst a
      cases l with
      | nil => rfl
      | cons b l =>
        have bad := (List.isChain_cons_cons.mp ch).1
        simp at bad
  | @cons x u y e p ih =>
    cases l with
    | nil => simp at hd
    | cons a l =>
      have ha : a = x := by simpa using hd
      subst a
      cases l with
      | nil =>
        have hxy : x = y := by simpa using last
        have bad := hp.nil_iff_eq.mpr hxy
        simp at bad
      | cons b l =>
        obtain ⟨first, rest⟩ := List.isChain_cons_cons.mp ch
        have hb : b = u := (hp.snd_of_toSubgraph_adj first).symm.trans (p.snd_cons e)
        subst b
        obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp nd
        have tailChain : (u :: l).IsChain p.toSubgraph.Adj := by
          apply rest.imp_of_mem_imp
          intro a b ha hb hab
          have ax : a ≠ x := fun h => fresh (h ▸ ha)
          have bx : b ≠ x := fun h => fresh (h ▸ hb)
          change (G.subgraphOfAdj e ⊔ p.toSubgraph).Adj a b at hab
          rcases Subgraph.sup_adj.mp hab with bad | good
          · simp [subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff', ax, bx, ax.symm, bx.symm] at bad
          · exact good
        rw [List.getLast?_cons_cons] at last
        exact congrArg (List.cons x) (ih hp.of_cons (u :: l) nodup tailChain rfl last)
