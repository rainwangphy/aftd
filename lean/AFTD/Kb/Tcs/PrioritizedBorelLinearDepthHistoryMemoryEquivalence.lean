import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelLinearDepthHistoryReduction
import AFTD.Kb.Tcs.PrioritizedBorelSparseClockStrategyPullback
import AFTD.Kb.Tcs.PrioritizedBorelSparseClockTotalHistoryBound
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.Op1385SparseClockArena
import AFTD.Kb.Tcs.PrioritizedBorelFiniteHiddenOpponentChoicesPositional
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.PrioritizedBorelSparseClockPreservesPayoff
import AFTD.Kb.Tcs.PrioritizedBorelPaddingOffsetMaxPriority
import AFTD.Kb.Tcs.HasWinningStrategyInMem
import AFTD.Kb.Tcs.PrioritizedBorelPayoffTailCongr
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins
import AFTD.Kb.Tcs.BorelGamePlayer

/-!
# prioritized_borel_linear_depth_history_memory_equivalence

Topic: automata   Node: d29e2d43c373

Provenance: original. Related work: arXiv:2611.10136, Conjecture 19. Sparse public clock for OP-1385.

Every three-priority game on a finite state type has a game on the same type with at most length(v)+1 distinct legal state sequences in total at each fixed public node v, combining all terminal states as in op1385PublicStateHistories H v. For every natural b, the proposition HasWinningStrategyInMem H b is equivalent to HasWinningStrategyInMem G b. In each game this proposition means that at least one player has a winning strategy with at most b memory states.
-/

namespace Op1385Clock

private def writeEdge {Q : Type} (w : List Bool) (e : TreeGameEdge Q 3) : TreeGameEdge Q 3 :=
  ⟨w,e.source_state,e.dir,e.prio,e.target_state⟩

private theorem read_write {Q : Type} (B : ℕ) (w : List Bool) (e : TreeGameEdge Q 3)
    (h : e.source_node = decode B w) : readEdge B (writeEdge w e) = e := by
  cases e with
  | mk v q b p r =>
    change v = decode B w at h
    subst v
    rfl

noncomputable def insertWaits {Q M : Type} (G : PrioritizedBorelGame Q 3) (B : ℕ)
    (pl : BorelGamePlayer) (σ : FiniteMemoryStrategy G pl M) : FiniteMemoryStrategy (arena G B) pl M where
  init_mem := σ.init_mem
  update m e := if active B e.source_node.length then σ.update m (readEdge B e) else m
  choice m w q := if active B w.length then writeEdge w (σ.choice m (decode B w) q) else ⟨w,q,false,0,q⟩
  choice_edge m w q ho := by
    change G.owner (decode B w,q) = pl at ho
    by_cases ha : active B w.length
    · rw [if_pos ha]
      obtain ⟨he,hv,hq⟩ := σ.choice_edge m (decode B w) q ho
      refine ⟨?_,rfl,hq⟩
      change if active B w.length then readEdge B (writeEdge w _) ∈ _ else _
      rw [if_pos ha]
      rw [read_write B w _ hv]
      exact he
    · rw [if_neg ha]
      refine ⟨?_,rfl,rfl⟩
      change if active B w.length then _ else _
      rw [if_neg ha]
      exact ⟨rfl,rfl,rfl⟩

theorem constant_inside {A : Type} {B : ℕ} (hB : 1 < B) (f : ℕ → A)
    (hstep : ∀ t, ¬active B t → f (t+1) = f t) (n : ℕ) :
    f (last B n) = f (start B n) := by
  have aux (i : ℕ) (hi : i ≤ gap B n) : f (start B n+i) = f (start B n) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have ht := timings hB n
      have hs : slot B (start B n+i) = n := (slot_iff hB _ _).mpr (by omega)
      have ha : ¬active B (start B n+i) := by unfold active; rw [hs]; omega
      rw [← Nat.add_assoc,hstep _ ha,ih (by omega)]
  rw [← (timings hB n).1]
  exact aux _ le_rfl

theorem forward {Q M : Type} (G : PrioritizedBorelGame Q 3) {B : ℕ} (hB : 1 < B) (pl : BorelGamePlayer)
    (σ : FiniteMemoryStrategy G pl M) (hw : PrioritizedBorelStrategyWins G pl σ) :
    PrioritizedBorelStrategyWins (arena G B) pl (insertWaits G B pl σ) := by
  intro ρ hleg hinit hnext hcons
  obtain ⟨m,hm,hu,hc⟩ := hcons
  let π (n : ℕ) := readEdge B (ρ (last B n))
  have nodes := op1385_play_nodes ρ hinit.1 (fun j => (hnext j).1)
  have hl (t : ℕ) : (ρ t).source_node.length = t := by rw [nodes,op1385FnPrefix,List.length_ofFn]
  have act (n : ℕ) : active B (ρ (last B n)).source_node.length := by rw [hl]; exact (congrArg (last B) (slot_last hB n)).symm
  have idle (t : ℕ) (ha : ¬active B t) : (ρ t).dir = false ∧ (ρ t).prio = 0 ∧ (ρ t).target_state = (ρ t).source_state := by
    have h := hleg t
    change (if active B (ρ t).source_node.length then _ else _) at h
    rwa [hl,if_neg ha] at h
  have hst (n : ℕ) : (ρ (last B n)).source_state = (ρ (start B n)).source_state :=
    constant_inside hB (fun t => (ρ t).source_state) (fun t ht => (hnext t).2.trans (idle t ht).2.2) n
  have hmem (n : ℕ) : m (last B n) = m (start B n) := constant_inside hB m (by
    intro t ht
    rw [hu]
    change (if active B (ρ t).source_node.length then _ else _) = _
    rw [hl,if_neg ht]) n
  have hπ (n : ℕ) : π n ∈ G.edges := by
    have h := hleg (last B n)
    change (if active B (ρ (last B n)).source_node.length then π n ∈ G.edges else _) at h
    rwa [if_pos (act n)] at h
  have hver (n : ℕ) : (π n).source_node = op1385FnPrefix (fun j => (ρ (last B j)).dir) n := by
    change decode B (ρ (last B n)).source_node = _
    apply List.ext_getElem
    · simp [decode,hl,slot_last hB,op1385FnPrefix]
    · intro i h₁ h₂
      have hlt : i < n := by simpa [op1385FnPrefix] using h₂
      have hlt' := last_strict hB hlt
      simp only [decode,List.getElem_ofFn,op1385FnPrefix]
      rw [nodes]
      simp [op1385FnPrefix,hlt']
  have hπinit : (π 0).source_node = [] ∧ (π 0).source_state = G.init_state :=
    ⟨(hver 0).trans (by simp [op1385FnPrefix]),(hst 0).trans (by simpa [start_zero,arena] using hinit.2)⟩
  have hπnext (n : ℕ) : (π (n+1)).source_node = (π n).source_node ++ [(π n).dir] ∧
      (π (n+1)).source_state = (π n).target_state := by
    refine ⟨by rw [hver,hver,op1385_fn_prefix_succ]; rfl,?_⟩
    exact (hst (n+1)).trans ((timings hB n).2 ▸ (hnext (last B n)).2)
  have hπcons : ∃ mem : ℕ → M, mem 0 = σ.init_mem ∧ (∀ n, mem (n+1) = σ.update (mem n) (π n)) ∧
      (∀ n, G.owner ((π n).source_node,(π n).source_state) = pl → π n = σ.choice (mem n) (π n).source_node (π n).source_state) := by
    refine ⟨fun n => m (last B n),(hmem 0).trans (by simpa [start_zero,insertWaits] using hm),?_,?_⟩
    · intro n
      change m (last B (n+1)) = σ.update (m (last B n)) (π n)
      rw [hmem (n+1),← (timings hB n).2,hu]
      exact if_pos (act n)
    · intro n ho
      have h := hc (last B n) ho
      have hh := congrArg (readEdge B) h
      change π n = readEdge B (if active B _ then writeEdge _ _ else _) at hh
      rw [if_pos (act n)] at hh
      have hv := (σ.choice_edge (m (last B n)) _ _ ho).2.1
      exact hh.trans (read_write B _ _ hv)
  have win := hw π hπ hπinit hπnext hπcons
  have hmax := max_on_clock hB (fun n => (π n).prio) (fun t => (ρ t).prio) (fun _ => rfl) (fun t ht => (idle t ht).2.1)
  have eqpay : op1385Payoff (arena G B) ρ ↔ op1385Payoff G π := by
    constructor
    · rintro ⟨p,hf,hh,hw⟩
      have h := (hmax p).mp ⟨hf,hh⟩
      exact ⟨p,h.1,h.2,hw⟩
    · rintro ⟨p,hf,hh,hw⟩
      have h := (hmax p).mpr ⟨hf,hh⟩
      exact ⟨p,h.1,h.2,hw⟩
  cases pl with
  | Eve => exact eqpay.mpr win
  | Adam => exact fun h => win (eqpay.mp h)

end Op1385Clock

theorem prioritized_borel_linear_depth_history_memory_equivalence {Q : Type} [Fintype Q] (G : PrioritizedBorelGame Q 3) :
    ∃ H : PrioritizedBorelGame Q 3, (∀ v, (op1385PublicStateHistories H v).ncard ≤ v.length+1) ∧
      ∀ b, HasWinningStrategyInMem H b ↔ HasWinningStrategyInMem G b := by
  let B := Fintype.card Q + 2
  have hB : 1 < B := by dsimp [B]; omega
  refine ⟨op1385SparseClockArena G B,prioritized_borel_sparse_clock_total_history_bound G hB (by dsimp [B]; omega),?_⟩
  intro b
  constructor
  · rintro ⟨pl,M,inst,hcard,σ,hwin⟩
    obtain ⟨τ,hτ⟩ := prioritized_borel_sparse_clock_strategy_pullback G hB pl σ hwin
    exact ⟨pl,M,inst,hcard,τ,hτ⟩
  · rintro ⟨pl,M,inst,hcard,σ,hwin⟩
    exact ⟨pl,M,inst,hcard,Op1385Clock.insertWaits G B pl σ,Op1385Clock.forward G hB pl σ hwin⟩
