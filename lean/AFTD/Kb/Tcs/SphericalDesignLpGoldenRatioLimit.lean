import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.SphericalDesignFisherNumber
import AFTD.Kb.Tcs.Op4252TransitionInBand
import AFTD.Kb.Tcs.SphericalDesignLpGoldenLower
import AFTD.Kb.Tcs.SphericalDesignLpGoldenUpper

/-!
# spherical_design_lp_golden_ratio_limit

Topic: combinatorics   Node: bad100b6880e

Provenance: helper lemma. step towards spherical_design_lp_golden_ratio_transition

For any real c > 0, letting d = n² + 2 − ⌊cn⌋, the ratio of the spherical design LP bound to the Fisher number tends to (c + √(c² + 4))/2 as n → ∞.
-/

open Filter Topology in
/-- Golden-ratio scaling limit of the spherical design LP bound along the transition band trajectory. -/
theorem spherical_design_lp_golden_ratio_limit (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ =>
      let d := n^2 + 2 - ⌊c * n⌋₊
      sSup (spherical_design_lp_values d (2*n)) /
        (spherical_design_fisher_number d (2*n) : ℝ))
      atTop (𝓝 ((c + Real.sqrt (c^2 + 4))/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let y := (c+Real.sqrt (c^2+4))/2
    filter_upwards [spherical_design_lp_golden_lower c hc ((y-a)/2)
      (by unfold y; linarith)] with n h
    exact lt_of_lt_of_le (by unfold y; linarith) h
  · intro b hb
    let y := (c+Real.sqrt (c^2+4))/2
    filter_upwards [spherical_design_lp_golden_upper c hc ((b-y)/2)
      (by unfold y; linarith)] with n h
    exact lt_of_le_of_lt h (by unfold y; linarith)
