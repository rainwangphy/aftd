import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeBiddingCubicCertificate
import AFTD.Kb.Tcs.MultislopeDeadlineTransfer
import AFTD.Kb.Tcs.MultislopeHorizonObstruction
import AFTD.Kb.Tcs.MultislopeMenu

/-!
# multislope_all_sizes_cubic_obstruction

Topic: online_algorithms   Node: 24d835c4b8f4

Provenance: helper lemma. Helper for randomized_multislope_ski_rental_cubic_gap (OP-3625), arXiv:2612.13287 §7. The rate also appears in https://research.luminaryoddities.org/LO-2026-0497/v/1. This proof follows the AFTD OP-3377 technique note of 2026-12-14 and its randomized extension.

There is C>0 such that for every n≥1 some multislope menu with n upgrades admits a finite oblivious horizon obstruction at exp(1)−C/n^(2/3).
-/

theorem multislope_all_sizes_cubic_obstruction :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∃ b l : ℕ → ℝ, multislope_menu n b l ∧
      multislope_horizon_obstruction n b l (Real.exp 1 - C / (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  open Finset in
    obtain ⟨C, hC, H⟩ := multislope_bidding_cubic_certificate
    refine ⟨C + Real.exp 1, by positivity, fun n hn => ?_⟩
    obtain ⟨d,w,A,hd,hd',hw,hw',hw0,ha,hA,hp,hb⟩ := H n hn
    let u := (n : ℝ) ^ ((2 : ℝ)/3)
    have hu : 0 < u := by unfold u; positivity
    refine ⟨d, multislope_deadline_transfer hd hd' hw hw' hw0 ha hA hp
      (show 0 < 1/u by positivity) (lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ ?_) hb)⟩
    · change (Real.exp 1 - (C+Real.exp 1)/u) * (1 + 1/u) ≤ Real.exp 1 - C/u
      field_simp
      linarith [Real.exp_pos 1]
    refine sum_nonneg fun i hi => mul_nonneg ?_ (sub_nonneg.mpr
      (hd' i (i+1) (Nat.lt_succ_self _) (mem_range.mp hi)).le)
    exact hw ▸ hw' i n (mem_range.mp hi).le le_rfl
