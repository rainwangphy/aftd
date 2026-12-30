import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergRankLimit
import AFTD.Kb.Tcs.AlternatingTverbergInsertionIff
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness

/-!
# alternating_tverberg_rate_gap

Topic: combinatorics   Node: 5d2355c36338

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Weighted variation route, state/campaigns/op_4489_tolerance_additivity/chambers.md.

Fix the number of colors. If the largest failing lengths without insertion witnesses obey a linear bound in the rank and one threshold minus one divided by rank exceeds its slope, then exact tolerance increments hold at every sufficiently large dimension.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
open Filter Topology

/-- Fix the number of colors. If the largest failing lengths without insertion witnesses obey a linear bound in the rank and one threshold minus one divided by rank exceeds its slope, then exact tolerance increments hold at every sufficiently large dimension. -/
theorem alternating_tverberg_rate_gap {r : ℕ} (hr : 2 ≤ r)
    (A B C : ℝ) (hA : 0 < A)
    (hbound : ∀ d : ℕ, 1 ≤ d →
      ¬ alternating_tverberg_insertion_witness d r (alternating_tverberg_number d r 0 - 1) →
      A * ((alternating_tverberg_number d r 0 : ℝ) - 1) ≤ B * ((d : ℝ) + 1) + C)
    (k : ℕ) (hk : 1 ≤ k)
    (hseed : B < A * (((alternating_tverberg_number (k-1) r 0 : ℝ) - 1) / k)) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℕ,
      alternating_tverberg_number d r t = alternating_tverberg_number d r 0 + r*t := by
  obtain ⟨L,hlim,hupper⟩ := alternating_tverberg_rank_limit hr
  have hgap : B < A * L :=
    hseed.trans_le (mul_le_mul_of_nonneg_left (hupper k hk) hA.le)
  have hC : Tendsto (fun j : ℕ => C / (j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hB : Tendsto (fun j : ℕ => B + C / (j : ℝ)) atTop (𝓝 B) := by
    simpa only [add_zero] using hC.const_add B
  obtain ⟨D,hD⟩ := eventually_atTop.1 (hB.eventually_lt (hlim.const_mul A) hgap)
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop D] with d hd hdD
  apply (alternating_tverberg_insertion_iff hd hr).mpr
  by_contra h
  have hpos : (0 : ℝ) < ((d+1 : ℕ) : ℝ) := by positivity
  have hlt : B + C / ((d+1 : ℕ) : ℝ) <
      A * (((alternating_tverberg_number (d+1-1) r 0 : ℝ) - 1) / ((d+1 : ℕ) : ℝ)) :=
    hD (d+1) (by omega)
  rw [← mul_div_assoc,lt_div_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne',
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hlt
  exact hlt.not_ge (hbound d hd h)
