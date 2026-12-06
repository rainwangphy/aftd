import AFTD.Prelude
import AFTD.Kb.Tcs.FinsetSupZero

/-!
# prophetOfflineExpectedValue

Topic: online_algorithms   Node: ba25ed68d4d8

Provenance: formalization of a published result. Source: arXiv:2612.01408 Section 2

For a measurable space Omega, a measure P on Omega, an implicit natural number n, and a sequence of random variables V : Fin n -> Omega -> Real, prophetOfflineExpectedValue P V is the integral over Omega with respect to P of finset_sup_zero Finset.univ (fun i => V i omega).
-/

/-- The expected offline prophet maximum of random sequence V under measure P. -/
noncomputable def prophetOfflineExpectedValue {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (V : Fin n → Ω → ℝ) : ℝ :=
  ∫ ω, finset_sup_zero Finset.univ (fun i => V i ω) ∂P
