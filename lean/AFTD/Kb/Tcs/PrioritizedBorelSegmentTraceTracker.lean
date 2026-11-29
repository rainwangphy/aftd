import AFTD.Prelude
import AFTD.Kb.Tcs.Op1385SegmentTrace
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.Enc1385Game

/-!
# prioritized_borel_segment_trace_tracker

Topic: automata   Node: fa4fdc0e7e4f

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Strategy compression for OP-1385.

If the endpoints of an unmarked segment determine its encoded trace, a memory component storing the last marked boundary and prefix recovers the encoded node and stays fixed on every unmarked edge.
-/

theorem prioritized_borel_segment_trace_tracker {Q : Type} [Fintype Q]
    (G : PrioritizedBorelGame Q 3) (cut : TreeGameEdge Q 3 → Prop)
    (huniq : ∀ u p v q a b, Op1385SegmentTrace G cut u p v q a →
      Op1385SegmentTrace G cut u p v q b → a = b) :
    ∃ (I : Type) (start : I) (view : I → List Bool → Q → Option (List Bool))
      (advance : I → TreeGameEdge Q 3 → I), view start [] G.init_state = some [] ∧
      (∀ i (e : TreeGameEdge Q 3) w, e ∈ G.edges → view i e.source_node e.source_state = some w →
        view (advance i e) (e.source_node ++ [e.dir]) e.target_state = some (w ++ enc1385Block e)) ∧
      (∀ i (e : TreeGameEdge Q 3), ¬cut e → advance i e = i) := by
  classical
  let I := List Bool × Q × List Bool
  let view (z : I) (v : List Bool) (q : Q) : Option (List Bool) :=
    if h : ∃ w, Op1385SegmentTrace G cut z.1 z.2.1 v q w then some (z.2.2 ++ h.choose) else none
  have view_of (z : I) (v : List Bool) (q : Q) (w : List Bool) (h : Op1385SegmentTrace G cut z.1 z.2.1 v q w) :
      view z v q = some (z.2.2 ++ w) := by
    have hx : ∃ a, Op1385SegmentTrace G cut z.1 z.2.1 v q a := ⟨w,h⟩
    simp only [view,dif_pos hx,huniq _ _ _ _ _ _ hx.choose_spec h]
  have seed (v : List Bool) (q : Q) (w : List Bool) : view (v,q,w) v q = some w := by
    simpa using view_of (v,q,w) v q [] .root
  let advance (z : I) (e : TreeGameEdge Q 3) : I :=
    if cut e then
      (e.source_node ++ [e.dir],e.target_state,(view z e.source_node e.source_state).getD [] ++ enc1385Block e)
    else z
  refine ⟨I,([],G.init_state,[]),view,advance,seed _ _ _,?_,?_⟩
  · intro z e w he hw
    by_cases hc : cut e
    · simp [advance,hc,hw,seed]
    · rw [show advance z e = z by simp [advance,hc]]
      have hx : ∃ a, Op1385SegmentTrace G cut z.1 z.2.1 e.source_node e.source_state a := by
        by_contra hn
        simp [view,hn] at hw
      have hval := Option.some.inj ((view_of _ _ _ _ hx.choose_spec).symm.trans hw)
      rw [view_of _ _ _ _ (.step e hx.choose_spec he hc),← hval,List.append_assoc]
  · intro z e hn
    simp [advance,hn]
