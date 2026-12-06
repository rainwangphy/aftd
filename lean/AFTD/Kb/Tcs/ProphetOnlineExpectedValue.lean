import AFTD.Prelude
import AFTD.Kb.Tcs.OnlineStoppingValue

/-!
# prophetOnlineExpectedValue

Topic: online_algorithms   Node: cddd10d6fc7e

Provenance: formalization of a published result. Source: arXiv:2612.01408 Section 2

The expected reward obtained by an online stopping rule tau on a random sequence V of length n with respect to measure P, defined as the integral of onlineStoppingValue tau (fun i => V i omega) with respect to P.
-/

/-- The expected payoff of an online stopping rule tau on random sequence V under measure P. -/
noncomputable def prophetOnlineExpectedValue {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    {n : ℕ} (V : Fin n → Ω → ℝ) (τ : (Fin n → ℝ) → Option (Fin n)) : ℝ :=
  ∫ ω, onlineStoppingValue τ (fun i => V i ω) ∂P
