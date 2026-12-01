import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeMinimalCopCounterexampleLosingHoleThroughEveryEdge
import AFTD.Kb.Tcs.CopWinOfGuardHandoffToInducedPrefix
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.HasCopWinStrategy

/-!
# pk_free_cop_bound_iff_middle_hole_states

Topic: graphs   Node: 765a8af2b604

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For any fixed k at least five, the k minus three cop bound for every finite connected graph with no induced k-vertex path is equivalent to capture from the middle vertex of three consecutive unoccupied sites on every induced k-cycle in those graphs, with all other sites occupied.
-/

universe u

theorem pk_free_cop_bound_iff_middle_hole_states (k : ℕ) (hk : 5≤k) :
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected → IsPkFree G k → HasCopWinStrategy G (k-3)) ↔
    (∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected → IsPkFree G k →
      ∀ (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k), s.val=1 → ∀ C : Fin (k-3) → V,
        Op606Canonical.aligned f C → CopsCanWinFrom G (k-3) C (f s)) := by
  classical
  constructor
  · intro all V _ G hc hp f s _ C _
    obtain ⟨A,hw⟩ := all V G hc hp
    have play := Op606Transfer.redeploy hc C A ∅ Set.univ (by simp) (by simp) (fun r _ => hw r)
    exact play (f s) (Set.mem_univ _)
  · intro center
    let claim (n : ℕ) := ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), Fintype.card V=n →
      G.Connected → IsPkFree G k → HasCopWinStrategy G (k-3)
    have all (n : ℕ) : claim n := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro V _ G size hc hp
        by_contra lose
        have min (T : Set V) (proper : T≠Set.univ) (conn : (G.induce T).Connected) :
            HasCopWinStrategy (G.induce T) (k-3) := by
          have ne : ∃ x, x∉T := by by_contra! full; exact proper (Set.eq_univ_of_forall full)
          obtain ⟨x,hx⟩ := ne
          apply ih (Fintype.card T) (size ▸ Fintype.card_subtype_lt hx) T (G.induce T) rfl conn
          rintro ⟨f⟩
          exact hp ⟨f.trans (SimpleGraph.Embedding.induce T)⟩
        by_cases edge : ∃ x y, G.Adj x y
        · obtain ⟨x,y,e⟩ := edge
          obtain ⟨f,s,hs,_,_,C,cov,lost⟩ :=
            pk_free_minimal_cop_counterexample_losing_hole_through_every_edge G hc hk hp lose min x y e
          exact lost (center V G hc hp f s hs C cov)
        · let v := hc.nonempty.some
          let i : Fin (k-3) := ⟨0,by omega⟩
          apply lose
          refine ⟨fun _ => v,fun r => .capture _ _ ⟨i,?_⟩⟩
          have walk {x y : V} (p : G.Walk x y) : x=y := by
            cases p with
            | nil => rfl
            | cons e _ => exact (edge ⟨_,_,e⟩).elim
          exact walk (hc v r).some
    exact fun V _ G => all (Fintype.card V) V G rfl
