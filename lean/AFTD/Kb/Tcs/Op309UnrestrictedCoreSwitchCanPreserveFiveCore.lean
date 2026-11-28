import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op309_unrestricted_core_switch_can_preserve_five_core

Topic: graphs   Node: 9a56c6da8f0e

Provenance: helper lemma. A graph-only obstruction to an unrestricted version of the OP-309 core-switch argument; experiments 42984 and 42985.

A connected five-regular 12-vertex graph has adjacent vertices whose deletion, followed by two disjoint nonedge contractions and two new edges, leaves an eight-vertex graph of minimum degree five.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
private def edgesG : List (Fin 12 × Fin 12) := [(0,3),(0,5),(0,7),(0,10),(0,11),(1,2),(1,4),(1,5),(1,6),(1,8),(2,4),(2,5),(2,9),(2,11),(3,7),(3,8),(3,9),(3,10),(4,6),(4,7),(4,8),(5,9),(5,10),(6,7),(6,8),(6,11),(7,11),(8,10),(9,10),(9,11)]
private def edgesQ : List (Fin 8 × Fin 8) := [(0,1),(0,3),(0,4),(0,5),(0,7),(1,2),(1,3),(1,4),(1,5),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,6),(4,5),(4,6),(4,7),(5,6),(6,7)]
private def G : SimpleGraph (Fin 12) where
  Adj a b := (a,b) ∈ edgesG ∨ (b,a) ∈ edgesG
  symm := ⟨by intro a b h; exact h.symm⟩
  loopless := ⟨by intro a; fin_cases a <;> decide⟩
private def Q : SimpleGraph (Fin 8) where
  Adj a b := (a,b) ∈ edgesQ ∨ (b,a) ∈ edgesQ
  symm := ⟨by intro a b h; exact h.symm⟩
  loopless := ⟨by intro a; fin_cases a <;> decide⟩
private instance : DecidableRel G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
private instance : DecidableRel Q.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
private theorem conn : G.Connected := by
  have r : ∀ a b : Fin 12, G.Adj a b → G.Reachable a b := fun a b h => h.reachable
  have h0 : ∀ v, G.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (r 0 5 (by decide)).trans (r 5 1 (by decide))
    · exact (r 0 5 (by decide)).trans (r 5 2 (by decide))
    · exact r 0 3 (by decide)
    · exact (r 0 7 (by decide)).trans (r 7 4 (by decide))
    · exact r 0 5 (by decide)
    · exact (r 0 7 (by decide)).trans (r 7 6 (by decide))
    · exact r 0 7 (by decide)
    · exact (r 0 3 (by decide)).trans (r 3 8 (by decide))
    · exact (r 0 3 (by decide)).trans (r 3 9 (by decide))
    · exact r 0 10 (by decide)
    · exact r 0 11 (by decide)
  exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
private theorem Gdegree (v : Fin 12) : (G.neighborSet v).ncard = 5 := by
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]
  fin_cases v <;> decide
private theorem Qdegree (v : Fin 8) : 5 ≤ (Q.neighborSet v).ncard := by
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]
  fin_cases v <;> decide

theorem op309_unrestricted_core_switch_can_preserve_five_core :
    ∃ G : SimpleGraph (Fin 12),
      (∀ a b : Fin 12, G.Adj a b ↔
        let edges : List (Fin 12 × Fin 12) := [(0, 3), (0, 5), (0, 7), (0, 10), (0, 11), (1, 2), (1, 4), (1, 5), (1, 6), (1, 8), (2, 4), (2, 5), (2, 9), (2, 11), (3, 7), (3, 8), (3, 9), (3, 10), (4, 6), (4, 7), (4, 8), (5, 9), (5, 10), (6, 7), (6, 8), (6, 11), (7, 11), (8, 10), (9, 10), (9, 11)]
        (a,b) ∈ edges ∨ (b,a) ∈ edges) ∧
      G.Connected ∧ (∀ v, (G.neighborSet v).ncard = 5) ∧ G.Adj 6 8 ∧
      ∃ Q : SimpleGraph (Fin 8),
        (∀ a b : Fin 8, Q.Adj a b ↔ a ≠ b ∧
          (s(a,b) = s((4 : Fin 8),7) ∨ s(a,b) = s((2 : Fin 8),3) ∨
            ∃ x y : Fin 12, x ≠ 6 ∧ x ≠ 8 ∧ y ≠ 6 ∧ y ≠ 8 ∧
              (let f : Fin 12 → Fin 8 := fun i =>
                if i = 0 then 0 else if i = 1 ∨ i = 7 then 1 else
                if i = 2 then 2 else if i = 3 then 3 else
                if i = 4 ∨ i = 10 then 4 else if i = 5 then 5 else
                if i = 9 then 6 else 7
               f x = a ∧ f y = b ∧ G.Adj x y))) ∧
        (∀ v, 5 ≤ (Q.neighborSet v).ncard) := by
  refine ⟨G, ?_, conn, Gdegree, ?_, Q, ?_, Qdegree⟩
  · intro a b; rfl
  · decide
  · intro a b
    fin_cases a <;> fin_cases b <;> decide
