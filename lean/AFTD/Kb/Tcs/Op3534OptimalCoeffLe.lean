import AFTD.Prelude
import AFTD.Kb.Tcs.CycleGapOptimalCoeff
import AFTD.Kb.Tcs.CycleGapRayleighMax

/-!
# op3534_optimal_coeff_le

Topic: graphs   Node: e6b06edcb7f1

Provenance: helper lemma. arXiv:2612.13631, OP-3534

For k, r : ℕ, any odd index g : Fin (2 * k) with g.val ≤ k, and any h : Fin (2 * k) → ℤ with ∑ j, h j = (r : ℤ), the optimal coefficient cycle_gap_optimal_coeff k r is at most cycle_gap_rayleigh_max k g h provided the set of Rayleigh maxima is bounded below.
-/

/-- The optimal coefficient is at most the Rayleigh maximum for any admissible gap vector. -/
theorem op3534_optimal_coeff_le (k r : ℕ) (g : Fin (2 * k)) (hg : Odd g.val ∧ g.val ≤ k)
    (h : Fin (2 * k) → ℤ) (hh : ∑ j, h j = (r : ℤ))
    (hbdd : BddBelow { cycle_gap_rayleigh_max k g' h' | (g' : Fin (2 * k)) (_ : Odd g'.val ∧ g'.val ≤ k)
      (h' : Fin (2 * k) → ℤ) (_ : ∑ j, h' j = (r : ℤ)) }) :
    cycle_gap_optimal_coeff k r ≤ cycle_gap_rayleigh_max k g h := by
  unfold cycle_gap_optimal_coeff
  exact csInf_le hbdd ⟨g, hg, h, hh, rfl⟩
