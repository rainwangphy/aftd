import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_retained_parameters

Topic: social_choice   Node: b6b258473a9c

Provenance: helper lemma. OP-4157, IN-2737. Joint private and shared price test for condorcet_clock_private_drift and condorcet_clock_shared_echo_price. See state/campaigns/condorcet_four_tools/clock_transfer.md.

If full raw credit W reaches the equal-input floor and the initial fast mass L is nonnegative and within the unadjusted cap, the two-branch retention is positive, keeps the cap, has reciprocal at least the constant floor and attains one budget.
-/

theorem condorcet_clock_retained_parameters (W L : ℝ)
    (lo : 62711768229/125000000000 ≤ W) (pl : 0 ≤ L)
    (bound : ClockQuad.β / W * L ≤ 21/50) :
    let p := max ((ClockQuad.β-249/1000*ClockEcho.room)/W)
      ((ClockQuad.β-ClockEcho.room)/(W-ClockEcho.room))
    0 < p ∧ 0 ≤ p*L ∧ p*L ≤ 21/50 ∧ ClockEcho.floorP ≤ 1/p ∧
    ∃ b : Bool, p * (W-ClockEcho.delta b) = ClockQuad.β-ClockEcho.cut b := by
  dsimp only
  set B : ℝ := (ClockQuad.β - 249 / 1000 * ClockEcho.room) / W with hB
  set A : ℝ := (ClockQuad.β - ClockEcho.room) / (W - ClockEcho.room) with hA
  have hWpos : 0 < W := by
    have h0 : 0 < (62711768229 / 125000000000 : ℝ) := by norm_num
    exact lt_of_lt_of_le h0 lo
  have hβW : ClockQuad.β ≤ W := by
    have hβ0 : ClockQuad.β < (62711768229 / 125000000000 : ℝ) := by
      norm_num [ClockQuad.β]
    exact le_trans (le_of_lt hβ0) lo
  have hroom_pos : 0 < ClockEcho.room := by
    norm_num [ClockEcho.room, ClockQuad.β]
  have hβ_room_pos : 0 < ClockQuad.β - ClockEcho.room := by
    norm_num [ClockEcho.room, ClockQuad.β]
  have hW_room_pos : 0 < W - ClockEcho.room := by
    have hroom_lt : ClockEcho.room < ClockQuad.β := by
      norm_num [ClockEcho.room, ClockQuad.β]
    linarith [hβW, hroom_lt]
  have hBnum_pos : 0 < ClockQuad.β - 249 / 1000 * ClockEcho.room := by
    norm_num [ClockEcho.room, ClockQuad.β]
  have hB_pos : 0 < B := by
    rw [hB]
    exact div_pos hBnum_pos hWpos
  have hA_pos : 0 < A := by
    rw [hA]
    exact div_pos hβ_room_pos hW_room_pos
  have hp_pos : 0 < max B A := lt_of_lt_of_le hB_pos (le_max_left B A)

  have hB_le : B ≤ ClockQuad.β / W := by
    rw [hB]
    apply div_le_div_of_nonneg_right
    · have hcr : 0 ≤ 249 / 1000 * ClockEcho.room := by positivity
      linarith
    · exact le_of_lt hWpos
  have hA_le : A ≤ ClockQuad.β / W := by
    rw [hA]
    rw [div_le_div_iff₀ hW_room_pos hWpos]
    nlinarith [hroom_pos, hβW]
  have hp_le : max B A ≤ ClockQuad.β / W := max_le hB_le hA_le

  have hfloor_pos : 0 < ClockEcho.floorP := by
    norm_num [ClockEcho.floorP, ClockEcho.room, ClockQuad.β]
  have hA_floor : A * ClockEcho.floorP =
      (62711768229 / 125000000000 - ClockEcho.room) / (W - ClockEcho.room) := by
    rw [hA]
    norm_num [ClockEcho.floorP]
    field_simp [ne_of_gt hW_room_pos, ne_of_gt hβ_room_pos]
  have hA_floor_le : A * ClockEcho.floorP ≤ 1 := by
    rw [hA_floor, div_le_one hW_room_pos]
    linarith [lo, hroom_pos]
  have hB_floor : B * ClockEcho.floorP =
      ((ClockQuad.β - 249 / 1000 * ClockEcho.room) *
        (62711768229 / 125000000000 - ClockEcho.room)) /
      (W * (ClockQuad.β - ClockEcho.room)) := by
    rw [hB]
    norm_num [ClockEcho.floorP]
    field_simp [ne_of_gt hWpos, ne_of_gt hβ_room_pos]
  have hB_floor_le : B * ClockEcho.floorP ≤ 1 := by
    rw [hB_floor, div_le_one (mul_pos hWpos hβ_room_pos)]
    have hconst :
        (ClockQuad.β - 249 / 1000 * ClockEcho.room) *
          (62711768229 / 125000000000 - ClockEcho.room) ≤
        (62711768229 / 125000000000) * (ClockQuad.β - ClockEcho.room) := by
      norm_num [ClockEcho.room, ClockQuad.β]
    have hWscale : (62711768229 / 125000000000) * (ClockQuad.β - ClockEcho.room) ≤
        W * (ClockQuad.β - ClockEcho.room) := by
      exact mul_le_mul_of_nonneg_right lo (le_of_lt hβ_room_pos)
    linarith
  have hp_floor_le : (max B A) * ClockEcho.floorP ≤ 1 := by
    rw [max_mul_of_nonneg B A (le_of_lt hfloor_pos)]
    exact max_le hB_floor_le hA_floor_le

  constructor
  · exact hp_pos
  constructor
  · exact mul_nonneg (le_of_lt hp_pos) pl
  constructor
  · exact (mul_le_mul_of_nonneg_right hp_le pl).trans bound
  constructor
  · rw [le_div_iff₀ hp_pos]
    simpa [mul_comm] using hp_floor_le
  · rcases le_total B A with hBA | hAB
    · refine ⟨true, ?_⟩
      rw [max_eq_right hBA]
      simp [ClockEcho.delta, ClockEcho.cut]
      rw [hA]
      field_simp [ne_of_gt hW_room_pos]
    · refine ⟨false, ?_⟩
      rw [max_eq_left hAB]
      simp [ClockEcho.delta, ClockEcho.cut]
      rw [hB]
      field_simp [ne_of_gt hWpos]
