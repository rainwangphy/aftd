import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsXos

/-!
# is_xos_zero

Topic: fair_division   Node: 4a21f695129b

Provenance: helper lemma. folklore

The constant zero valuation on subsets of a finite set is XOS.
-/

/-- The constant zero valuation is XOS. -/
lemma is_xos_zero {M : Type} [Fintype M] : is_xos (fun (_ : Finset M) => (0 : ℝ)) := by
  use {fun _ => 0}
  refine ⟨Finset.singleton_nonempty _, ?_, fun S => ⟨?_, ?_⟩⟩
  · intro w hw e
    rw [Finset.mem_singleton.mp hw]
  · intro w hw
    rw [Finset.mem_singleton.mp hw]
    simp
  · exact ⟨fun _ => 0, Finset.mem_singleton_self _, by simp⟩
