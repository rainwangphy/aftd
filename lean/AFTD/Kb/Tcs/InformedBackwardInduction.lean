import AFTD.Prelude
import AFTD.Kb.Tcs.ProphetInstance

/-!
# informedBackwardInduction

Topic: online_algorithms   Node: 9317074ec5b5

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 1.1

For an instance inst : ProphetInstance n, arrival permutation σ on Fin n, and utility u : NNReal → NNReal, informedBackwardInduction inst σ u is the function Nat → ℝ defined recursively by 0 at 0, and at k + 1 for k < n by the integral over inst.Ω of max (u (inst.X (σ ⟨n - 1 - k, _⟩) ω) : ℝ) prev with respect to inst.P, and 0 for k ≥ n.
-/

/-- Backward induction values of the informed dynamic program for order σ and utility u. -/
noncomputable def informedBackwardInduction {n : ℕ} (inst : ProphetInstance n)
    (σ : Equiv.Perm (Fin n)) (u : NNReal → NNReal) : ℕ → ℝ
| 0 => 0
| k + 1 =>
  if h : k < n then
    let prev := informedBackwardInduction inst σ u k
    let item := σ ⟨n - 1 - k, by omega⟩
    letI := inst.meas
    ∫ ω, max (u (inst.X item ω) : ℝ) prev ∂inst.P
  else 0
