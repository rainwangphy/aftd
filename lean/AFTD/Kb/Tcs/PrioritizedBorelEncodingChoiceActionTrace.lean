import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelEncodingControlledBlock
import AFTD.Kb.Tcs.PrioritizedBorelEncodingFollowFinal
import AFTD.Kb.Tcs.PrioritizedBorelEncodingFollowProperActions
import AFTD.Kb.Tcs.PrioritizedBorelEncodingActionsEqBlock
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.Enc1385Game
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.Enc1385BlockMoves
import AFTD.Kb.Tcs.Enc1385Follow
import AFTD.Kb.Tcs.Enc1385FollowActions
import AFTD.Kb.Tcs.BorelGamePlayer

/-!
# prioritized_borel_encoding_choice_action_trace

Topic: automata   Node: 3c591c565c5a

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Block-encoding reduction for OP-1385.

At a position owned by the phase strategy player, its entire block of direction-and-priority choices is the encoding of one legal original edge at that position.
-/

theorem prioritized_borel_encoding_choice_action_trace {Q M : Type} [Fintype Q]
    (G : PrioritizedBorelGame Q 3) (pl : BorelGamePlayer)
    (σ : FiniteMemoryStrategy (enc1385Game G) pl M)
    (m : M) (node v : List Bool) (q : Q) (ho : G.owner (v,q) = pl) :
    ∃ e ∈ G.edges, e.source_node = v ∧ e.source_state = q ∧
      enc1385FollowActions G pl σ m node ⟨v,q,[]⟩ (Fintype.card Q + 1) =
        enc1385BlockMoves e := by
  let st := enc1385Follow G pl σ m node ⟨v,q,[]⟩ (Fintype.card Q)
  let a := σ.choice st.1 st.2.1 st.2.2
  obtain ⟨bits,_,_,hs,e,he,hv,hq,hb,hp⟩ :=
    prioritized_borel_encoding_follow_final G pl σ m node v q ho
  let xs := enc1385FollowActions G pl σ m node ⟨v,q,[]⟩ (Fintype.card Q)
  have hxs := prioritized_borel_encoding_follow_proper_actions G pl σ m node v q ho _ le_rfl
  have hx : xs.map Prod.fst = bits := by
    have hh := hxs.1
    change xs.map Prod.fst = st.2.2.pending at hh
    change st.2.2 = _ at hs
    rw [hs] at hh
    exact hh
  refine ⟨e,he,hv,hq,?_⟩
  change xs ++ [(a.dir,a.prio)] = enc1385BlockMoves e
  change a.prio = e.prio at hp
  rw [hp]
  exact prioritized_borel_encoding_actions_eq_block e xs a.dir hxs.2 (hx ▸ hb)
