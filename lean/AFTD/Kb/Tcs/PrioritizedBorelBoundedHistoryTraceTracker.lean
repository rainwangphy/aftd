import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelBoundedStateHistoryIndices
import AFTD.Kb.Tcs.PrioritizedBorelStateHistoryExtend
import AFTD.Kb.Tcs.PrioritizedBorelEncodingTraceExtend
import AFTD.Kb.Tcs.Enc1385Trace
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.Enc1385Game
import AFTD.Kb.Tcs.PrioritizedBorelReverseStateHistoriesUnique

/-!
# prioritized_borel_bounded_history_trace_tracker

Topic: automata   Node: c08e858c33dd

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Block-encoding reduction for OP-1385.

If at most d legal state histories reach each position, an index in Fin d recovers the accumulated encoded branch from the visible position and updates it after every legal original edge.
-/

theorem prioritized_borel_bounded_history_trace_tracker {Q : Type} [Fintype Q]
    (G : PrioritizedBorelGame Q 3) (d : ℕ)
    (hb : ∀ v q, (op1385StateHistories G v q).ncard ≤ d) :
    ∃ (start : Fin d)
      (view : Fin d → List Bool → Q → Option (List Bool))
      (advance : Fin d → TreeGameEdge Q 3 → Fin d),
      view start [] G.init_state = some [] ∧
      ∀ i (e : TreeGameEdge Q 3) w, e ∈ G.edges →
        view i e.source_node e.source_state = some w →
        view (advance i e) (e.source_node ++ [e.dir]) e.target_state =
          some (w ++ enc1385Block e) := by
  classical
  let H (v : List Bool) (q : Q) := ↥(op1385StateHistories G v q)
  have hc := prioritized_borel_bounded_state_history_indices G d hb
  let idx (v : List Bool) (q : Q) : H v q → Fin d := (hc v q).choose
  have hi (v : List Bool) (q : Q) : Function.Injective (idx v q) := (hc v q).choose_spec
  let decode (v : List Bool) (q : Q) (i : Fin d) : Option (H v q) :=
    if h : ∃ t, idx v q t = i then some h.choose else none
  have inverse (v : List Bool) (q : Q) (h : H v q) :
      decode v q (idx v q h) = some h := by
    have hx : ∃ t, idx v q t = idx v q h := ⟨h,rfl⟩
    simp only [decode, dif_pos hx]
    exact congrArg some (hi v q hx.choose_spec)
  let root : H [] G.init_state := ⟨fun _ => G.init_state, rfl, rfl, fun i => Fin.elim0 i⟩
  let extend (e : TreeGameEdge Q 3) (t : H e.source_node e.source_state) (he : e ∈ G.edges) :
      H (e.source_node ++ [e.dir]) e.target_state :=
    let hh := prioritized_borel_state_history_extend G e.source_node e.source_state t.val t.property e he rfl rfl
    ⟨hh.choose,hh.choose_spec.1⟩
  have extTrace (e : TreeGameEdge Q 3) (t : H e.source_node e.source_state) (he : e ∈ G.edges) :
      enc1385Trace _ (extend e t he).val = enc1385Trace _ t.val ++ enc1385Block e := by
    apply prioritized_borel_encoding_trace_extend
    · exact (prioritized_borel_state_history_extend G _ _ t.val t.property e he rfl rfl).choose_spec.2
    · exact (extend e t he).property.2.1
  let start := idx [] G.init_state root
  let view (i : Fin d) (v : List Bool) (q : Q) :=
    (decode v q i).map (fun h => enc1385Trace v h.val)
  let advance (i : Fin d) (e : TreeGameEdge Q 3) :=
    if he : e ∈ G.edges then
      match decode e.source_node e.source_state i with
      | some t => idx _ _ (extend e t he)
      | none => start
    else start
  refine ⟨start,view,advance,?_,?_⟩
  · simp [view,start,inverse,enc1385Trace]
  · intro i e w he hw
    cases hd : decode e.source_node e.source_state i with
    | none => simp [view,hd] at hw
    | some t =>
      have htr : enc1385Trace e.source_node t.val = w := by simpa [view,hd] using hw
      simp [view,advance,he,hd,inverse,extTrace,htr]
