import AFTD.Prelude
import AFTD.Kb.Tcs.Op1385StateWalk
import AFTD.Kb.Tcs.Op1385SegmentTrace
import AFTD.Kb.Tcs.Enc1385Game
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.PrioritizedBorelGame

/-!
# prioritized_borel_no_double_cycle_segments

Topic: automata   Node: 820fb776c3ff

Provenance: helper lemma. State projections for arXiv:2611.10136, Conjecture 19. The equal-word double-cycle obstruction is the EDA condition in General Algorithms for Testing the Ambiguity of Finite Automata, https://cs.nyu.edu/~mohri/pub/amb.pdf.

If a finite state-transition graph admits at most one closed state walk for each start and public word, segments that stay inside a strongly connected component have uniquely determined encoded traces given their endpoints.
-/

set_option maxHeartbeats 900000

theorem op1385_walk_append {Q : Type} {T : Q → Bool → Q → Prop} {p q r : Q}
    {xs ys : List (Bool × Q)} (hx : Op1385StateWalk T p xs q) (hy : Op1385StateWalk T q ys r) :
    Op1385StateWalk T p (xs ++ ys) r := by
  induction hy with
  | root => simpa using hx
  | step _ b r he ih => simpa only [List.append_assoc] using ih.step b r he

theorem prioritized_borel_no_double_cycle_segments {Q : Type} [Fintype Q] (G : PrioritizedBorelGame Q 3)
    (T : Q → Bool → Q → Prop) (hT : ∀ e ∈ G.edges, T e.source_state e.dir e.target_state)
    (hcycle : ∀ q xs ys, Op1385StateWalk T q xs q → Op1385StateWalk T q ys q →
      xs.map Prod.fst = ys.map Prod.fst → xs = ys) :
    let cut := fun (e : TreeGameEdge Q 3) => ¬∃ xs, Op1385StateWalk T e.target_state xs e.source_state
    ∀ u p v q a b, Op1385SegmentTrace G cut u p v q a →
      Op1385SegmentTrace G cut u p v q b → a = b := by
  let cut (e : TreeGameEdge Q 3) := ¬∃ xs, Op1385StateWalk T e.target_state xs e.source_state
  let bits (a : Bool × Q) := a.1 :: enc1385StateCode a.2
  have extract {u p v q w} (hh : Op1385SegmentTrace G cut u p v q w) :
      ∃ xs, Op1385StateWalk T p xs q ∧ (∃ z, Op1385StateWalk T q z p) ∧
        v = u ++ xs.map Prod.fst ∧ w = xs.flatMap bits := by
    induction hh with
    | root => exact ⟨[],.root,⟨[],.root⟩,by simp,rfl⟩
    | step e _ he hc ih =>
      obtain ⟨xs,hxs,⟨z,hz⟩,hv,hw⟩ := ih
      have hback : ∃ t, Op1385StateWalk T e.target_state t e.source_state := Classical.not_not.mp hc
      obtain ⟨t,ht⟩ := hback
      exact ⟨xs ++ [(e.dir,e.target_state)],hxs.step _ _ (hT e he),⟨_,op1385_walk_append ht hz⟩,
        by simp [hv,List.append_assoc],by simp [hw,bits,enc1385Block]⟩
  dsimp only
  intro u p v q a b ha hb
  obtain ⟨x,hx,⟨z,hz⟩,hv,hw⟩ := extract ha
  obtain ⟨y,hy,_,hv',hw'⟩ := extract hb
  have hword := List.append_cancel_left (hv.symm.trans hv')
  have heq := hcycle p (x ++ z) (y ++ z) (op1385_walk_append hx hz) (op1385_walk_append hy hz) (by simp [hword])
  exact hw.trans ((congrArg (List.flatMap bits) (List.append_cancel_right heq)).trans hw'.symm)
