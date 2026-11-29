import AFTD.Prelude
import AFTD.Kb.Tcs.Enc1385Game
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.PrioritizedBorelGame

/-!
# prioritized_borel_state_predictor_trace_tracker

Topic: automata   Node: 2d0403ed2495

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Strategy compression for OP-1385.

A predictor of the next state yields an encoded-node memory component that stays unchanged on every correct prediction and is reset on an error.
-/

set_option maxHeartbeats 900000

private noncomputable def op1385PredictionStep {Q : Type} [Fintype Q]
    (P : List Bool → Q → Bool → Q) (z : List Bool × Q × List Bool) (b : Bool) :
    List Bool × Q × List Bool :=
  let q := P z.1 z.2.1 b
  (z.1 ++ [b],q,z.2.2 ++ (b :: enc1385StateCode q))

private theorem op1385_prediction_fold_node {Q : Type} [Fintype Q]
    (P : List Bool → Q → Bool → Q) (z : List Bool × Q × List Bool) (ds : List Bool) :
    (ds.foldl (op1385PredictionStep P) z).1 = z.1 ++ ds := by
  induction ds generalizing z with
  | nil => simp
  | cons b ds ih => simp [List.foldl_cons,ih,op1385PredictionStep,List.append_assoc]

theorem prioritized_borel_state_predictor_trace_tracker {Q : Type} [Fintype Q]
    (G : PrioritizedBorelGame Q 3) (P : List Bool → Q → Bool → Q) :
    ∃ (I : Type) (start : I) (view : I → List Bool → Q → Option (List Bool))
      (advance : I → TreeGameEdge Q 3 → I),
      view start [] G.init_state = some [] ∧
      (∀ i (e : TreeGameEdge Q 3) w, e ∈ G.edges → view i e.source_node e.source_state = some w →
        view (advance i e) (e.source_node ++ [e.dir]) e.target_state = some (w ++ enc1385Block e)) ∧
      (∀ i (e : TreeGameEdge Q 3), e.target_state = P e.source_node e.source_state e.dir → advance i e = i) := by
  classical
  let I := List Bool × Q × List Bool
  let scan (z : I) (v : List Bool) := (v.drop z.1.length).foldl (op1385PredictionStep P) z
  let view (z : I) (v : List Bool) (q : Q) : Option (List Bool) :=
    if (scan z v).1 = v ∧ (scan z v).2.1 = q then some (scan z v).2.2 else none
  have seed (v : List Bool) (q : Q) (w : List Bool) : view (v,q,w) v q = some w := by
    simp [view,scan]
  let advance (z : I) (e : TreeGameEdge Q 3) : I :=
    if e.target_state = P e.source_node e.source_state e.dir then z else
      (e.source_node ++ [e.dir], e.target_state, (view z e.source_node e.source_state).getD [] ++ enc1385Block e)
  refine ⟨I,([],G.init_state,[]),view,advance,seed _ _ _,?_,?_⟩
  · intro z e w _ hw
    by_cases ht : e.target_state = P e.source_node e.source_state e.dir
    · rw [show advance z e = z by simp [advance,ht]]
      have hc : (scan z e.source_node).1 = e.source_node ∧ (scan z e.source_node).2.1 = e.source_state := by
        by_contra hn
        simp [view,hn] at hw
      have hval : (scan z e.source_node).2.2 = w := by simpa only [view,if_pos hc,Option.some.injEq] using hw
      have hle : z.1.length ≤ e.source_node.length := by
        have eqn := op1385_prediction_fold_node P z (e.source_node.drop z.1.length)
        change (scan z e.source_node).1 = _ at eqn
        rw [hc.1] at eqn
        have hlen := congrArg List.length eqn
        simp only [List.length_append] at hlen
        omega
      have hs : scan z (e.source_node ++ [e.dir]) = op1385PredictionStep P (scan z e.source_node) e.dir := by
        simp [scan,List.drop_append_of_le_length hle,List.foldl_append]
      simp [view,hs,op1385PredictionStep,hc.1,hc.2,hval,← ht,enc1385Block]
    · simp [advance,ht,hw,seed]
  · intro z e ht
    simp [advance,ht]
