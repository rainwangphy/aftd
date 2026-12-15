import AFTD.Prelude

/-!
# ProphetInstance

Topic: online_algorithms   Node: ac3d64cc3da1

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 1.1

For a natural number n, ProphetInstance n is a bundled structure consisting of a sample space type Ω in Type, a measurable space meas on Ω, a measure P on Ω with proof isProb that P is a probability measure, a family X : Fin n → Ω → NNReal of n measurable random variables (meas_X), such that the coerced real-valued random variables fun ω => (X i ω : ℝ) are mutually independent under P (indep_X : iIndepFun (fun i ω => (X i ω : ℝ)) P) and integrable with respect to P (int_X : ∀ i, Integrable (fun ω => (X i ω : ℝ)) P).
-/

/-- An instance of n independent nonnegative random variables on a probability space. -/
structure ProphetInstance (n : ℕ) where
  Ω : Type
  meas : MeasurableSpace Ω
  P : MeasureTheory.Measure Ω
  isProb : MeasureTheory.IsProbabilityMeasure P
  X : Fin n → Ω → NNReal
  meas_X : letI := meas; ∀ i, Measurable (X i)
  indep_X : letI := meas; ProbabilityTheory.iIndepFun (fun i ω => (X i ω : ℝ)) P
  int_X : letI := meas; ∀ i, MeasureTheory.Integrable (fun ω => (X i ω : ℝ)) P
