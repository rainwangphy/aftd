import AFTD.Prelude
import AFTD.Kb.Tcs.IoEstimate

/-!
# io_estimate_ne_zero

Topic: online_algorithms   Node: 906335f8fa0f

Provenance: helper lemma. arXiv:2612.23967 Eq. 1

For any dimension d ≥ 1 and query point p in ℝ^d, the IO estimate vector io_estimate(p) is nonzero.
-/

/-- The estimate vector is nonzero for any query (arXiv:2612.23967, Eq. 1). -/
theorem io_estimate_ne_zero {d : ℕ} (hd : 1 ≤ d) (p : EuclideanSpace ℝ (Fin d)) :
    io_estimate hd p ≠ 0 := by
  by_cases hp : p = 0
  · subst hp
    simp only [io_estimate, if_true]
    intro h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x ⟨0, hd⟩) h
    simp at h1
  · simp only [io_estimate, if_neg hp]
    apply smul_ne_zero
    · exact inv_ne_zero (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
    · exact hp
