import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCovers

/-!
# pinwheel_covers_of_le

Topic: combinatorics   Node: b2733d3d1ed2

Provenance: helper lemma. step towards pinwheel_critical_horizon_bounded

If an instance covers N consecutive slots and N' ≤ N, then it covers N' consecutive slots: restrict the cover to the first N' slots.
-/

/-- A cover of N consecutive slots restricts to a cover of any shorter window of N' slots. -/
theorem pinwheel_covers_of_le {m : ℕ} (a : Fin m → ℕ) {N N' : ℕ} (h : pinwheel_covers a N) (hle : N' ≤ N) :
    pinwheel_covers a N' := by
  obtain ⟨f,hf⟩ := h
  exact ⟨fun i => f (Fin.castLE hle i),fun i j lt eq =>
    hf (Fin.castLE hle i) (Fin.castLE hle j) lt eq⟩
