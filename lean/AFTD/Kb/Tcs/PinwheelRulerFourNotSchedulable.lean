import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelRulerInstance
import AFTD.Kb.Tcs.PinwheelCovers
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.Tcs.PinwheelRulerCoverValid
import AFTD.Kb.Tcs.PinwheelRulerNotCoversTwoPow
import AFTD.Kb.Tcs.PinwheelRulerCover

/-!
# pinwheel_ruler_four_not_schedulable

Topic: combinatorics   Node: cb6c66fe61c6

Provenance: formalization of a published result. Source: arXiv:2612.45509 Corollary 4.1

The four-agent ruler instance with periods 2, 3, 5, 9 covers 15 consecutive slots and does not admit a covering schedule.
-/

/-- The four-agent ruler instance covers 15 slots and is unschedulable. -/
theorem pinwheel_ruler_four_not_schedulable : pinwheel_covers (pinwheel_ruler_instance 4) 15 ∧ ¬ pinwheel_cover_schedulable (pinwheel_ruler_instance 4) := by
  constructor
  · use pinwheel_ruler_cover 4
    intro t u htu heq
    have heq_val : padicValNat 2 (t.val + 1) = padicValNat 2 (u.val + 1) := congr_arg Fin.val heq
    have hsep := pinwheel_ruler_cover_valid 4 t u htu heq_val
    dsimp [pinwheel_ruler_instance]
    have hft : (pinwheel_ruler_cover 4 t : ℕ) = padicValNat 2 (t.val + 1) := rfl
    rw [hft]
    exact hsep
  · intro ⟨f, hf⟩
    apply pinwheel_ruler_not_covers_two_pow 4
    refine ⟨fun t => f t.val, ?_⟩
    intro t u htu heq
    have hsep := hf t.val u.val htu heq
    dsimp [pinwheel_ruler_instance] at hsep
    exact hsep
