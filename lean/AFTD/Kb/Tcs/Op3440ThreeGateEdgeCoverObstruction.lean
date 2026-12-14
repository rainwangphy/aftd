import AFTD.Prelude

/-!
# op3440_three_gate_edge_cover_obstruction

Topic: graphs   Node: 00f612a0eeb0

Provenance: helper lemma. Auxiliary three-contact model in work on OP-3440, arXiv:2612.14683, Conjecture 1. Experiments 61506. The example tests a proposed estimate for an exterior component, leaving the original conjecture open.

For each nonempty set X count its outside neighbors plus the number of the three designated gates meeting X. There exists a simple graph on 0 through 5 where this count is always at least three for singleton gates 0,1,4. There is a simple path of length five from 0 to 1 and a simple path P in order 0,1,2,3,4,5. No pair of simple paths from 0 and 4 to 1 covers all edges of P.
-/

open SimpleGraph SimpleGraph.Walk Finset in
theorem op3440_three_gate_edge_cover_obstruction :
    ∃ G : SimpleGraph (Fin 6),
      (∀ X : Finset (Fin 6), X.Nonempty →
        ∃ B : Finset (Fin 6), (∀ v, v ∈ B ↔ v ∉ X ∧ ∃ u ∈ X, G.Adj u v) ∧
          3 ≤ B.card + (X ∩ {0,1,4}).card) ∧
      (∃ Q : G.Walk 0 1, Q.IsPath ∧ Q.length = 5) ∧
      ∃ P : G.Walk 0 5, P.IsPath ∧ P.support = [0,1,2,3,4,5] ∧
        ¬ ∃ (R : G.Walk 0 1) (S : G.Walk 4 1),
           R.IsPath ∧ S.IsPath ∧ ∀ e ∈ P.edges, e ∈ R.edges ∨ e ∈ S.edges := by
  let G := SimpleGraph.fromRel fun i j : Fin 6 =>
    i.val+1 = j.val ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 5) ∨ (i = 3 ∧ j = 5)
  have h01 : G.Adj 0 1 := by unfold G; decide
  have h02 : G.Adj 0 2 := by unfold G; decide
  have h12 : G.Adj 1 2 := by unfold G; decide
  have h23 : G.Adj 2 3 := by unfold G; decide
  have h34 : G.Adj 3 4 := by unfold G; decide
  have h45 : G.Adj 4 5 := by unfold G; decide
  have h51 : G.Adj 5 1 := by unfold G; decide
  let P := cons h01 (cons h12 (cons h23 (cons h34 h45.toWalk)))
  let Q := cons h02 (cons h23 (cons h34 (cons h45 h51.toWalk)))
  refine ⟨G,?_,⟨Q,?_,rfl⟩,P,?_,rfl,?_⟩
  · have hh : ∀ X : Finset (Fin 6), X.Nonempty →
        3 ≤ (univ.filter fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj u v).card +
          (X ∩ {0,1,4}).card := by
      unfold G
      decide +kernel
    intro X hX
    exact ⟨univ.filter (fun v => v ∉ X ∧ ∃ u ∈ X, G.Adj u v),fun v => by simp,hh X hX⟩
  · rw [isPath_def]
    change ([0,2,3,4,5,1] : List (Fin 6)).Nodup
    decide
  · rw [isPath_def]
    change ([0,1,2,3,4,5] : List (Fin 6)).Nodup
    decide
  rintro ⟨R,S,hR,hS,cover⟩
  have h4 : (4 : Fin 6) ∈ R.support := by
    rcases cover s(4,5) (by simp [P,Adj.toWalk]) with h|h
    · exact R.fst_mem_support_of_mem_edges h
    rcases cover s(4,3) (by rw [Sym2.eq_swap]; simp [P,Adj.toWalk]) with g|g
    · exact R.fst_mem_support_of_mem_edges g
    exact absurd ((hS.eq_snd_of_mem_edges h).trans (hS.eq_snd_of_mem_edges g).symm) (by decide)
  have h10 := cover s(1,0) (by rw [Sym2.eq_swap]; simp [P,Adj.toWalk])
  have h12' := cover s(1,2) (by simp [P,Adj.toWalk])
  have hs1 : s(1,0) ∈ S.edges := by
    refine h10.resolve_left (fun h => ?_)
    rw [Sym2.eq_swap] at h
    rw [hR.eq_adj_toWalk_of_mem_edges h] at h4
    simp [Adj.toWalk] at h4
  have hr2 : s(1,2) ∈ R.edges := by
    refine h12'.resolve_right (fun h => ?_)
    exact absurd ((hS.eq_penultimate_of_mem_edges hs1).trans
      (hS.eq_penultimate_of_mem_edges h).symm) (by decide)
  obtain ⟨i,e,r,rfl⟩ := exists_eq_cons_of_ne (show (0 : Fin 6) ≠ 1 by decide) R
  have hi : i = 1 ∨ i = 2 := by
    have ho : ∀ i : Fin 6, G.Adj 0 i → i = 1 ∨ i = 2 := by unfold G; decide
    exact ho i e
  have hp := (cons_isPath_iff e r).mp hR
  rcases hi with rfl|rfl
  · rw [(isPath_iff_nil.mp hp.1).eq_nil] at h4
    simp at h4
  have h : s(2,1) ∈ r.edges := by
    rw [edges_cons,List.mem_cons] at hr2
    rw [Sym2.eq_swap]
    exact hr2.resolve_left (by decide)
  rw [hp.1.eq_adj_toWalk_of_mem_edges h] at h4
  simp [Adj.toWalk] at h4
