import AFTD.Prelude
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuCyclicPhaseRows
import AFTD.Kb.Tcs.LuOrthogonalAlphabetBound
import AFTD.Kb.Tcs.LuPermutationPhaseBound

/-!
# lu_cyclic_phase_bound

Topic: graphs   Node: fed4f2686b71

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Fourier cancellation for the coefficients of the trace of a cyclic transfer. Experiment 65011.

For a multiplicative phase on constant-one polynomials modulo X^(d+1), nontrivial at slot d≥2, sum its values on the weighted cyclic matching trace over L≥d−1 free nonzero weights with a fixed suffix of length at least d−1. The absolute value squared is at most (q−1)^(2(d−1)) q^(L−d+1).
-/

open LUPhase Finset Polynomial in
theorem lu_cyclic_phase_bound {F : Type} [Field F] [Fintype F]
    {d L : ℕ} {χ : F[X] → ℂ} (hd : 2 ≤ d) (hl : d-1 ≤ L) (hc : primitive d χ)
    (fixed : List F) (hf : d-1 ≤ fixed.length) :
    ‖∑ w ∈ words F L, χ (cycle (w++fixed))‖ ^ 2 ≤
      (↑(Nat.card F-1):ℝ)^(2*(d-1)) * (Nat.card F:ℝ)^(L-(d-1)) := by
  classical
  simpa using lu_permutation_phase_bound hd hl hc fixed hf (fun _ => PUnit.unit)
    (fun _ => id) (fun _ _ => Function.injective_id) (fun _ _ => rfl) PUnit.unit
