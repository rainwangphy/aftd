import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution

/-!
# condorcet_clock_retirement_tensor

Topic: social_choice   Node: 8083407b09f8

Provenance: helper lemma. OP-4157, IN-2737. Helper for condorcet_clock_private_drift via state/campaigns/condorcet_four_tools/clock_duration.md. Experiments 77798, 77801 and 77825.

Evaluate any trilinear price on the four features of each private clock by replacing each feature vector by its own average. All sums are finite. A helper commuting a weighted mean with a finite sum permits evaluating the three products in order.
-/

open ClockExit Finset
noncomputable def ClockExit.tensor (T : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (a b c : Fin 4 → ℝ) := ∑ i, ∑ j, ∑ k, T i j k * a i * b j * c k

theorem condorcet_clock_retirement_tensor
    (n : ℕ) (wa wb wc : ℕ → ℝ) (a b c : ℕ → Fin 4 → ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    triple n wa wb wc (fun i j k => ClockExit.tensor T (a i) (b j) (c k)) =
      ClockExit.tensor T (fun r => mean n wa (fun i => a i r))
        (fun r => mean n wb (fun i => b i r)) (fun r => mean n wc (fun i => c i r)) := by
  have sum_eq (w : ℕ → ℝ) (f : ℕ → Fin 4 → ℝ) :
      mean n w (fun i => ∑ j, f i j) = ∑ j, mean n w (fun i => f i j) := by
    unfold mean
    simp only [mul_sum]
    exact sum_comm
  have right (w f : ℕ → ℝ) (c : ℝ) :
      mean n w (fun m => f m*c) = mean n w f*c := by
    simp only [mean,sum_mul,mul_assoc]
  simp only [triple,tensor,sum_eq,mean_smul,right]
