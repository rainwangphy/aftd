import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergRankLimit
import AFTD.Kb.Tcs.AlternatingTverbergCyclicPower
import AFTD.Kb.Tcs.AlternatingTverbergToleranceUpperBound
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_cyclic_slope

Topic: combinatorics   Node: 98d14b775a6f

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Common endpoint construction for powers of failures. See state/campaigns/op_4489_tolerance_additivity/profiles.md.

For r ≥ 2 the sequence (c₀(k−1,r)−1)/k tends to a real limit L as k tends to infinity. For all positive even dimensions d, multiples m of r with m ≥ d+1, and tolerances t for which the alternating guarantee fails at m, one has m ≤ dL+rt.
-/

set_option maxHeartbeats 3900000
open Filter Topology

/-- For r ≥ 2 the sequence (c₀(k−1,r)−1)/k tends to a real limit L as k tends to infinity. For all positive even dimensions d, multiples m of r with m ≥ d+1, and tolerances t for which the alternating guarantee fails at m, one has m ≤ dL+rt. -/
theorem alternating_tverberg_cyclic_slope {r : ℕ} (hr : 2 ≤ r) :
    ∃ L : ℝ, Tendsto (fun k : ℕ =>
      ((alternating_tverberg_number (k-1) r 0 : ℝ) - 1) / k) atTop (𝓝 L) ∧
      ∀ d m t : ℕ, 1 ≤ d → Even d → d+1 ≤ m → r ∣ m →
        ¬ alternating_tverberg_tolerant d r t m → (m:ℝ) ≤ d*L+(r:ℝ)*t := by
  obtain ⟨L,hL,hb⟩ := alternating_tverberg_rank_limit hr
  refine ⟨L,hL,?_⟩
  intro d m t hd he hm hdiv bad
  by_contra! hi
  have pos : 0 < (m:ℝ) - d*L - (r:ℝ)*t := by linarith
  obtain ⟨a,ha⟩ := exists_nat_gt (L / ((m:ℝ)-d*L-(r:ℝ)*t))
  have big := (div_lt_iff₀ pos).mp ha
  have fail := alternating_tverberg_cyclic_power hr he hm hdiv le_rfl bad a
  let D := a*d+d
  have hsmall : a*m+m+1 ≤ alternating_tverberg_number D r (a*t+t) := by
    by_contra! hh
    unfold D at hh
    exact fail (alternating_tverberg_tolerant_mono _ _ _ _ _ (by omega)
      (alternating_tverberg_threshold_mem hr _))
  have step := hsmall.trans (alternating_tverberg_tolerance_upper_bound D r
    (show 1 ≤ D by unfold D; omega) hr (a*t+t))
  have hreal : (a:ℝ)*m+m+1 ≤ (alternating_tverberg_number D r 0:ℝ) +
      (r:ℝ)*((a:ℝ)*t+t) := by exact_mod_cast step
  have hb' := hb (D+1) (by omega)
  rw [Nat.add_sub_cancel] at hb'
  have bound := (div_le_iff₀ (by positivity : (0:ℝ) < ↑(D+1))).mp hb'
  dsimp [D] at hreal bound
  push_cast at bound
  linarith only [hreal,bound,big,pos]
