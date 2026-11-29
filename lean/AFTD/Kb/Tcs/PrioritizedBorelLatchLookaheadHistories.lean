import AFTD.Prelude
import AFTD.Kb.Tcs.Op1385LatchLookaheadGame
import AFTD.Kb.Tcs.PrioritizedBorelBoundedStateHistoryIndices
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.PrioritizedBorelReverseStateHistoriesUnique
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.Op1385LatchLookaheadStep
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# prioritized_borel_latch_lookahead_histories

Topic: automata   Node: e4e68b75e43d

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19. A four-state separation example for OP-1385, experiment 44458.

Along the all-zero public word of length n, at least n different legal state histories end at the same state in the four-state example.
-/

theorem prioritized_borel_latch_lookahead_histories
    (owner : List Bool × (Bool × Bool) → BorelGamePlayer) (W : Fin 3 → Set (ℕ → Bool)) (hW : ∀ p, MeasurableSet (W p))
    (n : ℕ) :
    n ≤ (op1385StateHistories (op1385LatchLookaheadGame owner W hW) (List.replicate n false) (true,false)).ncard := by
  classical
  let G := op1385LatchLookaheadGame owner W hW
  let v := List.replicate n false
  let states (j : Fin v.length) (i : Fin (v.length+1)) := (decide (j.val < i.val),false)
  have hh (j : Fin v.length) : states j ∈ op1385StateHistories G v (true,false) := by
    refine ⟨by simp [states,G,op1385LatchLookaheadGame],by simp [states,j.isLt],?_⟩
    intro i
    refine ⟨⟨v.take i.val,states j i.castSucc,v.get i,0,states j i.succ⟩,⟨?_,?_⟩,rfl,rfl,rfl,rfl⟩
    · change decide (j.val < i.val) ≤ decide (j.val < i.val+1)
      by_cases h : j.val < i.val
      · simp [h,Nat.lt_succ_of_lt h]
      · simp [h]
    · simp [v,states,List.get_eq_getElem]
  let enc (j : Fin v.length) : op1385StateHistories G v (true,false) := ⟨states j,hh j⟩
  have hinj : Function.Injective enc := by
    intro j k hjk
    have eqs : states j = states k := congrArg Subtype.val hjk
    have hj := congrArg Prod.fst (congrFun eqs j.castSucc)
    have hk := congrArg Prod.fst (congrFun eqs k.castSucc)
    apply Fin.ext
    simp [states] at hj hk
    omega
  let _ := Fintype.ofFinite (op1385StateHistories G v (true,false))
  simpa [v,Set.fintypeCard_eq_ncard] using Fintype.card_le_of_injective enc hinj
