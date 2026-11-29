import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelReachableStrategyTail
import AFTD.Kb.Tcs.PrioritizedBorelEventualHiddenShadow
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.Tcs.PrioritizedBorelStrategyHistory
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.PrioritizedBorelPayoffTailCongr
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# prioritized_borel_eventually_nonincreasing_memory_component

Topic: automata   Node: 09b223095288

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Strategy compression for OP-1385.

A well-ordered auxiliary memory component can be erased if eventually every update along each legal play weakly decreases that component, for every possible memory value. The remaining memory type is preserved.
-/

theorem prioritized_borel_eventually_nonincreasing_memory_component {Q M I : Type} {k : ℕ}
    [LinearOrder I] [WellFoundedLT I]
    (G : PrioritizedBorelGame Q k) (pl : BorelGamePlayer) (σ : FiniteMemoryStrategy G pl (M × I))
    (hw : PrioritizedBorelStrategyWins G pl σ)
    (hevent : ∀ π : ℕ → TreeGameEdge Q k, (∀ n, π n ∈ G.edges) →
      (π 0).source_node = [] ∧ (π 0).source_state = G.init_state →
      (∀ n, (π (n+1)).source_node = (π n).source_node ++ [(π n).dir] ∧
        (π (n+1)).source_state = (π n).target_state) →
      ∃ N, ∀ n ≥ N, ∀ m i, (σ.update (m,i) (π n)).2 ≤ i) :
    ∃ τ : FiniteMemoryStrategy G pl M, PrioritizedBorelStrategyWins G pl τ := by
  classical
  let R (m : M) (v : List Bool) (q : Q) : Set I := { i | ∃ h, PrioritizedBorelStrategyHistory G pl σ h (m,i) v q }
  let pick (m : M) (v : List Bool) (q : Q) : I :=
    if h : (R m v q).Nonempty then (wellFounded_lt.has_min _ h).choose else σ.init_mem.2
  have best (m v q) (h : (R m v q).Nonempty) :
      pick m v q ∈ R m v q ∧ ∀ i ∈ R m v q, pick m v q ≤ i := by
    rw [show pick m v q = (wellFounded_lt.has_min _ h).choose by simp [pick,h]]
    have hh := (wellFounded_lt.has_min _ h).choose_spec
    exact ⟨hh.1,fun i hi => le_of_not_gt (hh.2 i hi)⟩
  let τ : FiniteMemoryStrategy G pl M := {
    init_mem := σ.init_mem.1
    update := fun m e => (σ.update (m,pick m e.source_node e.source_state) e).1
    choice := fun m v q => σ.choice (m,pick m v q) v q
    choice_edge := fun m v q ho => σ.choice_edge _ v q ho }
  refine ⟨τ,?_⟩
  intro π hl hi hn hcons
  obtain ⟨m,hm0,hmu,hmc⟩ := hcons
  let r (n : ℕ) := pick (m n) (π n).source_node (π n).source_state
  let U (n : ℕ) := σ.update (m n,r n) (π n)
  have hfirst (n : ℕ) : m (n+1) = (U n).1 := hmu n
  have nxt (n : ℕ) (hr : r n ∈ R (m n) (π n).source_node (π n).source_state) :
      (U n).2 ∈ R (m (n+1)) (π (n+1)).source_node (π (n+1)).source_state := by
    obtain ⟨h,hh⟩ := hr
    rw [hfirst,(hn n).1,(hn n).2]
    exact ⟨_,PrioritizedBorelStrategyHistory.step (π n) hh (hl n) rfl rfl (hmc n)⟩
  have reach (n : ℕ) : (R (m n) (π n).source_node (π n).source_state).Nonempty := by
    induction n with
    | zero =>
      rw [hm0,hi.1,hi.2]
      exact ⟨σ.init_mem.2,[],PrioritizedBorelStrategyHistory.root⟩
    | succ n ih => exact ⟨_,nxt n (best _ _ _ ih).1⟩
  have hle (n : ℕ) : r (n+1) ≤ (U n).2 := (best _ _ _ (reach (n+1))).2 _ (nxt n (best _ _ _ (reach n)).1)
  obtain ⟨N,hN⟩ := hevent π hl hi hn
  have hdec (n : ℕ) (ha : N ≤ n) : r (n+1) ≤ r n := by
    exact (hle n).trans (hN n ha _ _)
  obtain ⟨K,hK,hstable⟩ := op1385_eventually_antitone_well_order_stabilizes r N hdec
  have hu' (n : ℕ) (hn : K ≤ n) : (m (n+1),r (n+1)) = σ.update (m n,r n) (π n) := by
    apply Prod.ext
    · exact hfirst n
    · change r (n+1) = (U n).2
      apply le_antisymm (hle n)
      have eqr : r n = r (n+1) := (hstable n hn).trans (hstable (n+1) (by omega)).symm
      exact le_trans (hN n (by omega) _ _) eqr.le
  have hwin := prioritized_borel_reachable_strategy_tail G pl σ hw π hl hi hn K (fun n => (m n,r n))
    (best _ _ _ (reach K)).1 hu' (fun n _ ho => hmc n ho)
  cases pl <;> exact hwin
