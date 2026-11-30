import AFTD.Prelude
import AFTD.Kb.Tcs.SwitchQk

/-!
# switch_qk_zero

Topic: learning   Node: c57a55aba7ac

Provenance: helper lemma. arXiv:2611.28727 Sec. 1.1

For every natural number k, switch_qk k 0 equals 1.
-/

/-- The threshold Q_k(0) equals 1 for any switch budget k. -/
theorem switch_qk_zero (k : ℕ) : switch_qk k 0 = 1 := by
  rw [switch_qk.eq_def]
  simp
