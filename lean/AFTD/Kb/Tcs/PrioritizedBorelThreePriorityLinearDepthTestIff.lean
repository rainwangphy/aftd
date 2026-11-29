import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelStateReindexPullback
import AFTD.Kb.Tcs.PrioritizedBorelSparseClockTotalHistoryBound
import AFTD.Kb.Tcs.PrioritizedBorelSparseClockStrategyPullback
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.Op1385SparseClockArena
import AFTD.Kb.Tcs.HasWinningStrategyInMem
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins
import AFTD.Kb.Tcs.BorelGamePlayer

/-!
# prioritized_borel_three_priority_linear_depth_test_iff

Topic: automata   Node: 469e5a92a963

Provenance: original. Related work: arXiv:2611.10136, Conjecture 19. Sparse public clock for OP-1385.

Fix a universe u. The following two existence assertions are equivalent. First, there exists a computable function f from natural numbers to natural numbers such that for every finite type Q in universe u and every three-priority game G on Q, HasWinningStrategyInMem G (f (Fintype.card Q)) holds. Second, there exists a computable function g from natural numbers to natural numbers such that for every natural n and every three-priority game H on Fin n, the following implication holds. If for every fixed public node v the total number of distinct legal state sequences of H along v, combining all terminal states as in op1385PublicStateHistories H v, is at most length(v)+1, then HasWinningStrategyInMem H (g n) holds.
-/

theorem prioritized_borel_three_priority_linear_depth_test_iff.{u} :
    (∃ bound : ℕ → ℕ, Computable bound ∧ ∀ (Q : Type u) [Fintype Q] (G : PrioritizedBorelGame Q 3),
        HasWinningStrategyInMem G (bound (Fintype.card Q))) ↔
    (∃ bound : ℕ → ℕ, Computable bound ∧ ∀ n (H : PrioritizedBorelGame (Fin n) 3),
      (∀ v, (op1385PublicStateHistories H v).ncard ≤ v.length+1) →
        HasWinningStrategyInMem H (bound n)) := by
  constructor
  · rintro ⟨f,hf,hall⟩
    refine ⟨f,hf,?_⟩
    intro n H _
    let F : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    have hu := hall _ (op1385ReindexGame H F)
    have hh : Fintype.card (ULift.{u} (Fin n)) = n := by simp
    rw [hh] at hu
    exact prioritized_borel_state_reindex_pullback H F _ hu
  · rintro ⟨f,hf,hsmall⟩
    refine ⟨f,hf,?_⟩
    intro Q inst G
    let F := Fintype.equivFin Q
    let D := op1385ReindexGame G F
    let B := Fintype.card Q+2
    have hB : 1 < B := by dsimp [B]; omega
    have hcard : Fintype.card (Fin (Fintype.card Q)) ≤ B := by simp [B]
    have hw := hsmall _ (op1385SparseClockArena D B) (prioritized_borel_sparse_clock_total_history_bound D hB hcard)
    obtain ⟨pl,M,hfin,hm,σ,hs⟩ := hw
    obtain ⟨τ,hτ⟩ := prioritized_borel_sparse_clock_strategy_pullback D hB pl σ hs
    exact prioritized_borel_state_reindex_pullback G F _ ⟨pl,M,hfin,hm,τ,hτ⟩
