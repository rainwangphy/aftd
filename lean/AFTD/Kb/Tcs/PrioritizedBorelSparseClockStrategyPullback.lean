import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelSparseClockPreservesPayoff
import AFTD.Kb.Tcs.PrioritizedBorelFiniteHiddenOpponentChoicesPositional
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.PrioritizedBorelPayoffTailCongr
import AFTD.Kb.Tcs.Op1385SparseClockArena

/-!
# prioritized_borel_sparse_clock_strategy_pullback

Topic: automata   Node: eff7eb49ed25

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19. Exponential public padding of three-priority Borel games in OP-1385, experiment 44462.

Any winning strategy in the padded game pulls back to a winning strategy for the same player using the very same memory type in the original game.
-/

set_option maxHeartbeats 600000

namespace Op1385Clock

def idleMem {Q M : Type} (G : PrioritizedBorelGame Q 3) (B : ℕ) (pl : BorelGamePlayer)
    (σ : FiniteMemoryStrategy (arena G B) pl M) (m : M) (v : List Bool) (q : Q) : ℕ → M
  | 0 => m
  | i+1 => σ.update (idleMem G B pl σ m v q i) (idleEdge B v q i)

def decisionMem {Q M : Type} (G : PrioritizedBorelGame Q 3) (B : ℕ) (pl : BorelGamePlayer)
    (σ : FiniteMemoryStrategy (arena G B) pl M) (m : M) (v : List Bool) (q : Q) :=
  idleMem G B pl σ m v q (gap B v.length)

noncomputable def pull {Q M : Type} (G : PrioritizedBorelGame Q 3) {B : ℕ} (hB : 1 < B) (pl : BorelGamePlayer)
    (σ : FiniteMemoryStrategy (arena G B) pl M) : FiniteMemoryStrategy G pl M where
  init_mem := σ.init_mem
  update m e := σ.update (decisionMem G B pl σ m e.source_node e.source_state) (realEdge B e)
  choice m v q := readEdge B (σ.choice (decisionMem G B pl σ m v q) (node B v (gap B v.length)) q)
  choice_edge m v q ho := by
    have hown : (arena G B).owner (node B v (gap B v.length),q) = pl := by
      change G.owner (decode B (encode B v ++ List.replicate _ false),q) = pl
      rwa [decode_phase hB _ _ le_rfl]
    have hs := σ.choice_edge (decisionMem G B pl σ m v q) _ _ hown
    have hh := real_outgoing G hB v q _ hs.1 hs.2.1 hs.2.2
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

theorem expand_source {Q : Type} {B : ℕ} (hB : 1 < B) (π : ℕ → TreeGameEdge Q 3)
    (hl : ∀ n, (π n).source_node.length = n) (t : ℕ) :
    (expand B π t).source_node = node B (π (slot B t)).source_node (t - start B (slot B t)) ∧
    (expand B π t).source_state = (π (slot B t)).source_state := by
  by_cases ha : active B t
  · have he := timings hB (slot B t)
    have hs : gap B (π (slot B t)).source_node.length = t - start B (slot B t) := by
      rw [hl]; change t = last B (slot B t) at ha; omega
    simp only [expand,if_pos ha,realEdge,hs,and_self]
  · simp [expand,ha,idleEdge]

theorem expand_legal {Q : Type} (G : PrioritizedBorelGame Q 3) {B : ℕ} (hB : 1 < B)
    (π : ℕ → TreeGameEdge Q 3) (hleg : ∀ n, π n ∈ G.edges)
    (hi : (π 0).source_node = [] ∧ (π 0).source_state = G.init_state)
    (hn : ∀ n, (π (n+1)).source_node = (π n).source_node ++ [(π n).dir] ∧
      (π (n+1)).source_state = (π n).target_state) :
    (∀ t, expand B π t ∈ (arena G B).edges) ∧
    ((expand B π 0).source_node = [] ∧ (expand B π 0).source_state = (arena G B).init_state) ∧
    ∀ t, (expand B π (t+1)).source_node = (expand B π t).source_node ++ [(expand B π t).dir] ∧
      (expand B π (t+1)).source_state = (expand B π t).target_state := by
  have hl (n : ℕ) : (π n).source_node.length = n := by
    rw [op1385_play_nodes π hi.1 (fun j => (hn j).1),op1385FnPrefix,List.length_ofFn]
  have hs := expand_source hB π hl
  have h0 : slot B 0 = 0 := by simpa [start_zero] using slot_start hB 0
  refine ⟨?_,?_,?_⟩
  · intro t
    by_cases ha : active B t
    · simp only [expand,if_pos ha]
      exact real_legal G hB _ (hleg _)
    · simp only [expand,if_neg ha]
      apply idle_legal G hB
      rw [hl]
      have ht := inside hB t
      have he := timings hB (slot B t)
      change t ≠ last B (slot B t) at ha
      omega
  · rw [(hs 0).1,(hs 0).2,h0,hi.1,hi.2]
    exact ⟨rfl,rfl⟩
  · intro t
    let n := slot B t
    have ht := inside hB t
    have he := timings hB n
    rw [(hs (t+1)).1,(hs (t+1)).2]
    by_cases ha : active B t
    · have hend : t = last B n := ha
      have hts : t+1 = start B (n+1) := (congrArg (·+1) hend).trans he.2
      rw [hts,slot_start hB]
      simp only [Nat.sub_self,expand,if_pos ha]
      change node B (π (n+1)).source_node 0 = (realEdge B (π n)).source_node ++ [(π n).dir] ∧
        (π (n+1)).source_state = (π n).target_state
      refine ⟨?_,(hn n).2⟩
      rw [(hn n).1]
      simp [node,realEdge,encode_snoc]
    · rw [idle_succ hB t ha]
      simp only [expand,if_neg ha,idleEdge]
      change node B (π n).source_node (t+1-start B n) =
        node B (π n).source_node (t-start B n) ++ [false] ∧ _
      have heq : t+1-start B n = (t-start B n)+1 := by change start B n ≤ t ∧ _ at ht; omega
      exact ⟨by rw [heq]; simp [node,List.replicate_succ',List.append_assoc],trivial⟩

theorem transfer {Q M : Type} (G : PrioritizedBorelGame Q 3) {B : ℕ} (hB : 1 < B) (pl : BorelGamePlayer)
    (σ : FiniteMemoryStrategy (arena G B) pl M) (hw : PrioritizedBorelStrategyWins (arena G B) pl σ) :
    PrioritizedBorelStrategyWins G pl (pull G hB pl σ) := by
  intro π hleg hi hn hcons
  obtain ⟨m,hm0,hup,hchoice⟩ := hcons
  have hl (n : ℕ) : (π n).source_node.length = n := by
    rw [op1385_play_nodes π hi.1 (fun j => (hn j).1),op1385FnPrefix,List.length_ofFn]
  let μ (t : ℕ) := let n := slot B t
    idleMem G B pl σ (m n) (π n).source_node (π n).source_state (t - start B n)
  have h0 : slot B 0 = 0 := by simpa [start_zero] using slot_start hB 0
  obtain ⟨hE,hinit,hnext⟩ := expand_legal G hB π hleg hi hn
  have hconsistent : ∃ mem : ℕ → M, mem 0 = σ.init_mem ∧
      (∀ t, mem (t+1) = σ.update (mem t) (expand B π t)) ∧
      (∀ t, (arena G B).owner ((expand B π t).source_node,(expand B π t).source_state) = pl →
        expand B π t = σ.choice (mem t) (expand B π t).source_node (expand B π t).source_state) := by
    refine ⟨μ,by simpa [μ,h0,idleMem,pull] using hm0,?_,?_⟩
    · intro t
      let n := slot B t
      have he := timings hB n
      have hs : start B n ≤ t := (inside hB t).1
      by_cases ha : active B t
      · have hend : t = last B n := ha
        have hts : t+1 = start B (n+1) := (congrArg (·+1) hend).trans he.2
        have hgap : t-start B n = gap B (π n).source_node.length := by rw [hl]; omega
        have hmu : μ t = decisionMem G B pl σ (m n) (π n).source_node (π n).source_state := by
          change idleMem _ _ _ _ _ _ _ (t-start B n) = _
          rw [hgap]; rfl
        have hsucc : μ (t+1) = m (n+1) := by simp [μ,hts,slot_start hB,idleMem]
        rw [hsucc,hmu]
        simp only [expand,if_pos ha]
        exact hup n
      · have hslot := idle_succ hB t ha
        have hz : t+1-start B n = t-start B n+1 := by omega
        change idleMem _ _ _ _ _ _ _ _ = _
        rw [hslot]
        change idleMem _ _ _ _ _ _ _ (t+1-start B n) = _
        rw [hz]
        simp only [idleMem,expand,if_neg ha]
        rfl
    · intro t ho
      let n := slot B t
      have he := timings hB n
      obtain ⟨hle,hv,hq⟩ := σ.choice_edge (μ t) _ _ ho
      by_cases ha : active B t
      · have hend : t = last B n := ha
        have hgap : t-start B n = gap B (π n).source_node.length := by rw [hl]; omega
        have hh : expand B π t = realEdge B (π n) := by simp only [expand,if_pos ha,n]
        rw [hh] at ho hle hv hq ⊢
        have horig : G.owner ((π n).source_node,(π n).source_state) = pl := by
          change G.owner (decode B (encode B _ ++ List.replicate _ false),_) = pl at ho
          rwa [decode_phase hB _ _ le_rfl] at ho
        have hmu : μ t = decisionMem G B pl σ (m n) (π n).source_node (π n).source_state := by
          change idleMem _ _ _ _ _ _ _ (t-start B n) = _
          rw [hgap]; rfl
        have hch := hchoice n horig
        change π n = readEdge B (σ.choice (decisionMem G B pl σ (m n) _ _) _ _) at hch
        rw [← hmu] at hch
        have hout := real_outgoing G hB _ _ _ hle hv hq
        exact (congrArg (realEdge B) hch).trans hout.2.2.2
      · have hh : expand B π t = idleEdge B (π n).source_node (π n).source_state (t-start B n) := by simp only [expand,if_neg ha,n]
        rw [hh] at hle hv hq ⊢
        apply (idle_unique G hB _ _ _ _ _ hle hv hq).symm
        rw [hl]
        have hpos := inside hB t
        change start B n ≤ t ∧ t ≤ last B n at hpos
        change t ≠ last B n at ha
        omega
  have hwin := hw (expand B π) hE hinit hnext hconsistent
  have heq := expand_payoff G hB π
  cases pl with
  | Eve => exact heq.mp hwin
  | Adam => exact fun h => hwin (heq.mpr h)

end Op1385Clock

theorem prioritized_borel_sparse_clock_strategy_pullback {Q M : Type} (G : PrioritizedBorelGame Q 3)
    {B : ℕ} (hB : 1 < B) (pl : BorelGamePlayer) (σ : FiniteMemoryStrategy (op1385SparseClockArena G B) pl M)
    (hw : PrioritizedBorelStrategyWins (op1385SparseClockArena G B) pl σ) :
    ∃ τ : FiniteMemoryStrategy G pl M, PrioritizedBorelStrategyWins G pl τ := ⟨Op1385Clock.pull G hB pl σ,Op1385Clock.transfer G hB pl σ hw⟩
