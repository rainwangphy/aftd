import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelEncodingChoiceActionTrace
import AFTD.Kb.Tcs.PrioritizedBorelExpandedBlockStrategySimulation
import AFTD.Kb.Tcs.PrioritizedBorelEncodingReplayBoundary
import AFTD.Kb.Tcs.PrioritizedBorelExpandedPlayLegal
import AFTD.Kb.Tcs.PrioritizedBorelExpandedPlayPayoff
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.Enc1385Game
import AFTD.Kb.Tcs.Enc1385BlockMoves
import AFTD.Kb.Tcs.Enc1385ExpandedPlay
import AFTD.Kb.Tcs.Enc1385FollowActions
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.Tcs.Enc1385Replay

/-!
# prioritized_borel_phase_strategy_transfer

Topic: automata   Node: 065facccb219

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Block-encoding reduction for OP-1385.

Given an index that decodes and updates the phase branch at every reached original position, a winning phase strategy with memory M transfers to an original winning strategy with memory M times the index type. The second memory component starts and updates exactly as specified by the index.
-/

set_option maxHeartbeats 900000

private theorem s3ChoiceExists {Q M : Type} [Fintype Q] (G : PrioritizedBorelGame Q 3)
    (pl : BorelGamePlayer) (σ : FiniteMemoryStrategy (enc1385Game G) pl M)
    (m : M) (node v : List Bool) (q : Q) :
    ∃ e ∈ G.edges, e.source_node = v ∧ e.source_state = q ∧
        (G.owner (v,q) = pl → enc1385FollowActions G pl σ m node ⟨v,q,[]⟩
          (Fintype.card Q + 1) = enc1385BlockMoves e) := by
  by_cases ho : G.owner (v,q) = pl
  · obtain ⟨e,he,hv,hq,hb⟩ := prioritized_borel_encoding_choice_action_trace G pl σ m node v q ho
    exact ⟨e,he,hv,hq,fun _ => hb⟩
  · obtain ⟨e,he,hv,hq⟩ := G.edges_outgoing v q
    exact ⟨e,he,hv,hq,fun h => (ho h).elim⟩

private noncomputable def s3Pull {Q M I : Type} [Fintype Q] (G : PrioritizedBorelGame Q 3)
    (pl : BorelGamePlayer) (σ : FiniteMemoryStrategy (enc1385Game G) pl M)
    (start : I) (view : I → List Bool → Q → Option (List Bool)) (advance : I → TreeGameEdge Q 3 → I) :
    FiniteMemoryStrategy G pl (M × I) where
  init_mem := (σ.init_mem,start)
  update m e := ((enc1385Replay G pl σ m.1
    ((view m.2 e.source_node e.source_state).getD [])
    ⟨e.source_node,e.source_state,[]⟩ e).1,advance m.2 e)
  choice m v q := (s3ChoiceExists G pl σ m.1 ((view m.2 v q).getD []) v q).choose
  choice_edge m v q _ := by
    have hh := (s3ChoiceExists G pl σ m.1 ((view m.2 v q).getD []) v q).choose_spec
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

theorem prioritized_borel_phase_strategy_transfer {Q M I : Type} [Fintype Q]
    (G : PrioritizedBorelGame Q 3) (pl : BorelGamePlayer)
    (σ : FiniteMemoryStrategy (enc1385Game G) pl M)
    (start : I) (view : I → List Bool → Q → Option (List Bool))
    (advance : I → TreeGameEdge Q 3 → I)
    (hstart : view start [] G.init_state = some [])
    (hadv : ∀ i (e : TreeGameEdge Q 3) w, e ∈ G.edges →
      view i e.source_node e.source_state = some w →
      view (advance i e) (e.source_node ++ [e.dir]) e.target_state = some (w ++ enc1385Block e))
    (hw : PrioritizedBorelStrategyWins (enc1385Game G) pl σ) :
    ∃ τ : FiniteMemoryStrategy G pl (M × I), τ.init_mem.2 = start ∧
      (∀ m e, (τ.update m e).2 = advance m.2 e) ∧ PrioritizedBorelStrategyWins G pl τ := by
  let τ := s3Pull G pl σ start view advance
  refine ⟨τ,rfl,fun _ _ => rfl,?_⟩
  intro π hπ hinit hnext hconsistent
  obtain ⟨mem,hm0,hmstep,hmchoice⟩ := hconsistent
  let E := enc1385ExpandedPlay G π
  let L := Fintype.card Q + 1
  let μ : ℕ → M := Nat.rec σ.init_mem (fun t m => σ.update m (E t))
  have hu (t : ℕ) : μ (t+1) = σ.update (μ t) (E t) := rfl
  obtain ⟨hlegalE,hinitE,hnextE⟩ := prioritized_borel_expanded_play_legal G π hπ hinit hnext
  have sim := fun n => prioritized_borel_expanded_block_strategy_simulation G pl σ π n μ hu hnextE
  have inv (n : ℕ) : (mem n).1 = μ (n*L) ∧
      view (mem n).2 (π n).source_node (π n).source_state = some (E (n*L)).source_node := by
    induction n with
    | zero =>
      rw [hm0,Nat.zero_mul]
      constructor
      · rfl
      · change view start (π 0).source_node (π 0).source_state = some (E 0).source_node
        rw [hinit.1,hinit.2,hinitE.1]
        exact hstart
    | succ n ih =>
      let R := enc1385Replay G pl σ (μ (n*L)) (E (n*L)).source_node
        ⟨(π n).source_node,(π n).source_state,[]⟩ (π n)
      have hb := (sim n).1
      change (μ ((n+1)*L),(E ((n+1)*L)).source_node,(E ((n+1)*L)).source_state) = R at hb
      have hnode : (E ((n+1)*L)).source_node = (E (n*L)).source_node ++ enc1385Block (π n) :=
        (congrArg (fun z => z.2.1) hb).trans
          (prioritized_borel_encoding_replay_boundary G pl σ (μ (n*L)) (E (n*L)).source_node _ _ (π n)).1
      rw [hmstep]
      constructor
      · change (enc1385Replay G pl σ (mem n).1
          ((view (mem n).2 (π n).source_node (π n).source_state).getD [])
          ⟨(π n).source_node,(π n).source_state,[]⟩ (π n)).1 = μ ((n+1)*L)
        rw [ih.1,ih.2]
        exact (congrArg Prod.fst hb).symm
      · change view (advance (mem n).2 (π n)) (π (n+1)).source_node (π (n+1)).source_state =
          some (E ((n+1)*L)).source_node
        rw [(hnext n).1,(hnext n).2,hnode]
        exact hadv _ _ _ (hπ n) ih.2
  have hchoiceE (t : ℕ) (ho : (enc1385Game G).owner ((E t).source_node,(E t).source_state) = pl) :
      E t = σ.choice (μ t) (E t).source_node (E t).source_state := by
    let n := t/L
    let i := t%L
    have hi : i < L := Nat.mod_lt _ (Nat.succ_pos _)
    have ht : n*L+i = t := Nat.div_add_mod' t L
    have horig : G.owner ((π n).source_node,(π n).source_state) = pl := ho
    have hc := hmchoice n horig
    let choiceData := s3ChoiceExists G pl σ (mem n).1
      ((view (mem n).2 (π n).source_node (π n).source_state).getD []) (π n).source_node (π n).source_state
    have hx := choiceData.choose_spec.2.2.2 horig
    change π n = choiceData.choose at hc
    rw [← hc,(inv n).1,(inv n).2] at hx
    rw [← ht]
    exact (sim n).2 horig hx i hi
  have hwin := hw E hlegalE hinitE hnextE ⟨μ,rfl,hu,hchoiceE⟩
  have hiff := prioritized_borel_expanded_play_payoff G π
  cases pl with
  | Eve => exact hiff.mp hwin
  | Adam => exact fun h => hwin (hiff.mpr h)
