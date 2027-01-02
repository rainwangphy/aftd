import AFTD.Prelude
import AFTD.Kb.Tcs.IsPathRainbowCommon

/-!
# op_4899_rainbow_common_threshold_ge

Topic: combinatorics   Node: 126c8644b48d

Provenance: helper lemma. arXiv:2612.51107 Theorem A

For any integer ℓ, if the path on ℓ vertices with ℓ - 1 edges is (ℓ-1)-rainbow uncommon, then any threshold q* such that the path is q-rainbow common for all q ≥ q* must satisfy ℓ ≤ q*.
-/

/-- If P_ℓ is (ℓ-1)-rainbow uncommon, then any commonness threshold q* must be at least ℓ. -/
theorem op_4899_rainbow_common_threshold_ge (ℓ q_star : ℕ)
    (h_uncommon : ¬ is_path_rainbow_common (ℓ - 1) (ℓ - 1))
    (h_thresh : ∀ q : ℕ, q_star ≤ q → is_path_rainbow_common (ℓ - 1) q) :
    ℓ ≤ q_star := by
  by_contra h
  exact h_uncommon (h_thresh (ℓ - 1) (by omega))
