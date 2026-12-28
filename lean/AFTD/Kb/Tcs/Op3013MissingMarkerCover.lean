import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013EarlyMarkerCover
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013LateMarkerCover
import AFTD.Kb.Tcs.Op3013LateMarkerReduction
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013JumpResidualCover

/-!
# op_3013_missing_marker_cover

Topic: automata   Node: 932b5f0f4bca

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Remaining step of op_3013_marker_reduction after the linear early-marker cover. See sharing.md.

There is an absolute integer C such that, for finite alphabets, advancing counters with rejecting state d<n and arbitrary letter labels, at most C n admissible factors exclude the short bounded-excess prepared words outside GateWidth.Share.covered. These have positive r, interior suffix exponents, fail the cubic inequalities and have no early marker at the selected ancestor scale.
-/

theorem op_3013_missing_marker_cover :
    ∃ C : ℕ, ∀ {α : Type} [Finite α] (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ),
      d < n → (∀ q a, q+1 ≤ f q a) →
      GateWidth.Forces f n d (C*n) (fun w =>
        GateWidth.Cycle.Test f t n d (fun e r _ =>
          let M := n-(d+1)
          4*(d-r) < M ∧ e < M+M/4 ∧ ¬GateWidth.Share.covered t n d w e r) w) := by
  obtain ⟨C, cover⟩ := op_3013_late_marker_cover
  refine ⟨893000+C, ?_⟩
  intro α _ f t n d hd hf
  have reduce := op_3013_late_marker_reduction f t n d hd hf
  refine (reduce.joint (cover f t n d hd hf)).mono (by rw [Nat.add_mul]) ?_
  rintro w ⟨step, stop⟩ e r D ready prep pos hw rt td ⟨small, _, miss⟩
  obtain ⟨strict, late⟩ := step e r D ready pos hw rt td small miss
  exact stop e r D ready prep pos hw strict td small miss late
