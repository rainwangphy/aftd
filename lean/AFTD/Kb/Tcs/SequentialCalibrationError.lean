import AFTD.Prelude

/-!
# sequential_calibration_error

Topic: online_algorithms   Node: f6d0ec2c00e5

Provenance: formalization of a published result. Source: arXiv:2612.20611 Section 2, calibration error CE. Specialization to rational reports, extending the same formula to arbitrary rationals, with unused grid points omitted.

For any list H of rational forecasts paired with binary outcomes, the unnormalized calibration error is a real number. For each distinct rational p occurring as a forecast, sum the residuals y minus p over exactly those rounds reporting p, interpreting true as one and false as zero. Sum the absolute values of these sums over the distinct reports, with unused reports contributing zero.
-/

noncomputable def sequential_calibration_error (H : List (ℚ × Bool)) : ℝ := ∑ p ∈ (H.map Prod.fst).toFinset,
    |(H.map (fun z => if z.1 = p then (if z.2 then (1:ℝ) else 0) - (p:ℝ) else 0)).sum|
