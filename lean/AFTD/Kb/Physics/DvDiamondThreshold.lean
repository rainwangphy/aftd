import AFTD.Prelude

/-!
# dv_diamond_threshold

Topic: quantum_mechanics   Node: 4b518bfbbd39

Provenance: original. Related work: arXiv:2612.01750

For a measure ν on ℝ and real excess density δ, dv_diamond_threshold ν δ is the supremum sSup in ℝ of the set of all t ≥ 0 such that the sequence of expected values n ↦ ∫ x, x ∂(orbit t n) converges to 1 as n → ∞ (in nhds 1), where for each t : ℝ the sequence of measures orbit t n is defined inductively: orbit t 0 = ENNReal.ofReal (p + δ) • Measure.map (fun y => Real.exp (-t * y)) ν + ENNReal.ofReal (1 - (p + δ)) • Measure.dirac 0 with p = (Real.sqrt 5 - 1) / 2, and orbit t (n + 1) is the pushforward of the 4-fold product measure Measure.pi (fun _ => orbit t n) under the map fun v : Fin 4 → ℝ => 1 - (max 0 (2 * ((1 + Real.sqrt (1 - v 0 * v 1)) / 2) * ((1 + Real.sqrt (1 - v 2 * v 3)) / 2) - 1)) ^ 2.
-/

/-- The critical initial link quality parameter T_Y(δ) for discrete-variable diamond percolation. -/
noncomputable def dv_diamond_threshold (ν : MeasureTheory.Measure ℝ) (δ : ℝ) : ℝ :=
  let p : ℝ := (Real.sqrt 5 - 1) / 2
  let ell : ℝ → ℝ := fun x => (1 + Real.sqrt (1 - x)) / 2
  let join : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d =>
    1 - (max 0 (2 * ell (a * b) * ell (c * d) - 1)) ^ 2
  let step : MeasureTheory.Measure ℝ → MeasureTheory.Measure ℝ := fun μ =>
    MeasureTheory.Measure.map (fun v : Fin 4 → ℝ => join (v 0) (v 1) (v 2) (v 3))
      (MeasureTheory.Measure.pi fun _ => μ)
  let rec orbit (t : ℝ) : ℕ → MeasureTheory.Measure ℝ
    | 0 => ENNReal.ofReal (p + δ) • MeasureTheory.Measure.map (fun y => Real.exp (-t * y)) ν +
           ENNReal.ofReal (1 - (p + δ)) • MeasureTheory.Measure.dirac 0
    | n + 1 => step (orbit t n)
  sSup {t : ℝ | 0 ≤ t ∧ Filter.Tendsto (fun n => ∫ x, x ∂(orbit t n)) Filter.atTop (nhds 1)}
