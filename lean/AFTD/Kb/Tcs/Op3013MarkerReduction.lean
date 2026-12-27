import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013EarlyMarkerCover
import AFTD.Kb.Tcs.Op3013BoundedExcessReduction
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.LanguageWidth
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.IsCompositeLanguage

/-!
# op_3013_marker_reduction

Topic: automata   Node: 70008d86de02

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §5. Sharing the initial tests for dyadic suffix bands in the double-logarithmic upper bound, as in sharing.md.

It suffices for OP-3013 to cover with an absolute linear cost the short bounded-excess prepared words outside the cubic range, away from the exponent endpoints, with positive r and with no early marker at the selected ancestor scale.
-/

theorem op_3013_marker_reduction (C : ℕ)
    (missing : ∀ {α : Type} [Finite α] (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ),
      d < n → (∀ q a, q+1 ≤ f q a) →
      GateWidth.Forces f n d (C*n) (fun w =>
        GateWidth.Cycle.Test f t n d (fun e r _ =>
          let M := n-(d+1)
          4*(d-r) < M ∧ e < M+M/4 ∧ ¬GateWidth.Share.covered t n d w e r) w)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (α : Type) [Finite α] (L : Language α),
      (L : Set (List α)).Finite → is_composite_language L →
      (language_width L : ℝ) ≤ A * (myhill_nerode_index L : ℝ) := by
  apply op_3013_bounded_excess_reduction (100000000000000000000000000000000+C)
  intro α _ f t n d hd hf
  have pos := op_3013_early_marker_cover f t n d hd hf
  refine (pos.joint (missing f t n d hd hf)).mono (by rw [Nat.add_mul]) ?_
  rintro w ⟨yes,no⟩ e r D ready ok h hw rt td ⟨small,low⟩
  by_cases covered : GateWidth.Share.covered t n d w e r
  · exact yes e r D ready ok h hw rt td covered
  exact no e r D ready ok h hw rt td ⟨small,low,covered⟩
