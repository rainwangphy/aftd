import AFTD.Prelude

/-!
# dp_condition_iff_midpoint_interval

Topic: fair_division   Node: ce7aaef465c6

Provenance: helper lemma. arXiv:2612.46071 Section 3

For any real numbers total, val, and b, the absolute difference |val - (total - val)| is at most b if and only if val lies in the interval [(total - b) / 2, (total + b) / 2].
-/

/-- Equivalence between an absolute difference of at most b from the complement sum and lying in the midpoint interval [(total - b) / 2, (total + b) / 2]. -/
theorem dp_condition_iff_midpoint_interval (total val b : ℝ) :
    |val - (total - val)| ≤ b ↔ (total - b) / 2 ≤ val ∧ val ≤ (total + b) / 2 := by
  rw [abs_le]
  constructor
  · intro h
    constructor <;> linarith
  · intro h
    constructor <;> linarith
