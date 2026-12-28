import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergRankStep
import AFTD.Kb.Tcs.AlternatingTverbergRankLimit
import AFTD.Kb.Tcs.AlternatingTverbergNumber

/-!
# alternating_tverberg_asymptotic_additivity

Topic: combinatorics   Node: 63b1f2f0d9a7

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1, equation (1) and Lemma 2. The rank join uses arbitrary homogeneous sequences.

Fix r ≥ 2. For every positive ε and all sufficiently large dimensions d, simultaneously for all tolerances t, the threshold cₜ(d,r) is at least c₀(d,r)+rt−εd.
-/

set_option maxHeartbeats 3000000
open Filter Topology

/-- Fix r ≥ 2. For every positive ε and all sufficiently large dimensions d, simultaneously for all tolerances t, the threshold cₜ(d,r) is at least c₀(d,r)+rt−εd. -/
theorem alternating_tverberg_asymptotic_additivity {r : ℕ} (hr : 2 ≤ r) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d ≥ D, ∀ t : ℕ,
      (alternating_tverberg_number d r 0 : ℝ) + (r:ℝ)*t ≤
        (alternating_tverberg_number d r t : ℝ) + ε*d := by
  obtain ⟨L,hl,hup⟩ := alternating_tverberg_rank_limit hr
  intro ε hε
  have ha : L - ε/2 < L := by linarith
  have ht : Tendsto (fun k : ℕ => L / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨D,hD⟩ := eventually_atTop.1
    (((hl.eventually (lt_mem_nhds ha)).and
      (ht.eventually (gt_mem_nhds (half_pos hε)))).and (eventually_ge_atTop 1))
  refine ⟨D,fun d hd t => ?_⟩
  obtain ⟨⟨hlo,hL⟩,hd'⟩ := hD d hd
  have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he := (lt_div_iff₀ hdpos).mp hlo
  have he' := (div_lt_iff₀ hdpos).mp hL
  have hh := (div_le_iff₀ (show (0 : ℝ) < ((d+1 : ℕ):ℝ) by positivity)).mp
    (hup (d+1) (by omega))
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hh
  have hstep := alternating_tverberg_rank_step hr (d-1) t
  rw [Nat.sub_add_cancel hd'] at hstep
  have hn : alternating_tverberg_number (d-1) r 0 + r*t ≤ alternating_tverberg_number d r t := by omega
  have hs : (alternating_tverberg_number (d-1) r 0 : ℝ) + (r:ℝ)*t ≤
      (alternating_tverberg_number d r t : ℝ) := by exact_mod_cast hn
  linarith
