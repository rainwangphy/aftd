import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrefixCompression

/-!
# condorcet_clock_private_past

Topic: social_choice   Node: 81394942e737

Provenance: helper lemma. OP-4157, IN-2719. See state/campaigns/condorcet_four_tools/clock_echo_box.md.

The cumulative private echo probability with three matched exponential inputs and a fourth input that stays ready but silent is bounded above by its continuous formula at the same geometric time plus twice the tick size.
-/

lemma condorcet_clock_private_past_step_eq (h z α β γ : ℝ) :
    let z_next := z + h * (1 - z)
    let sa := 1 - z * α
    let sb := 1 - α
    let ta := 1 - z * β
    let tb := 1 - β
    let ua := 1 - z * γ
    let ub := 1 - γ
    let I_val := ClockPrivate.A ta tb ua ub * sa - ClockPrivate.B ta tb ua ub * sb
    let Delta := (ClockEcho.past z_next α β γ + 2 * h * z_next) - (ClockEcho.past z α β γ + 2 * h * z)
    Delta - h * I_val = h^2 * (1 - z) / 12 * (
      (24 - 4 * (1 - z) * (α * β + β * γ + γ * α)) +
      3 * α * β * γ * (h * (1 - z)^2 + (1 - z) * (1 + 3 * z))
    ) := by
  intro z_next sa sb ta tb ua ub I_val Delta
  dsimp [Delta, I_val, sa, sb, ta, tb, ua, ub, z_next, ClockEcho.past, ClockEcho.pairSum, ClockPrivate.A, ClockPrivate.B]
  ring

lemma condorcet_clock_private_past_step_nonneg (h z α β γ : ℝ)
    (hh : 0 ≤ h) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (ha0 : 0 ≤ α) (ha1 : α ≤ 1)
    (hb0 : 0 ≤ β) (hb1 : β ≤ 1)
    (hc0 : 0 ≤ γ) (hc1 : γ ≤ 1) :
    0 ≤ h^2 * (1 - z) / 12 * (
      (24 - 4 * (1 - z) * (α * β + β * γ + γ * α)) +
      3 * α * β * γ * (h * (1 - z)^2 + (1 - z) * (1 + 3 * z))
    ) := by
  have hz_sub : 0 ≤ 1 - z := by linarith
  have hab : α * β ≤ 1 := by nlinarith
  have hbc : β * γ ≤ 1 := by nlinarith
  have hca : γ * α ≤ 1 := by nlinarith
  have hsum : α * β + β * γ + γ * α ≤ 3 := by linarith
  have hp1 : 0 ≤ 24 - 4 * (1 - z) * (α * β + β * γ + γ * α) := by
    have : (1 - z) * (α * β + β * γ + γ * α) ≤ 1 * 3 := by
      have : 0 ≤ α * β + β * γ + γ * α := by positivity
      nlinarith
    linarith
  have hp2 : 0 ≤ 3 * α * β * γ * (h * (1 - z)^2 + (1 - z) * (1 + 3 * z)) := by
    have : 0 ≤ 3 * α * β * γ := by positivity
    have : 0 ≤ h * (1 - z)^2 + (1 - z) * (1 + 3 * z) := by
      have : 0 ≤ h * (1 - z)^2 := by positivity
      have : 0 ≤ 1 + 3 * z := by linarith
      have : 0 ≤ (1 - z) * (1 + 3 * z) := by positivity
      positivity
    positivity
  have hpos : 0 ≤ h^2 * (1 - z) / 12 := by positivity
  positivity

theorem condorcet_clock_private_past (h : ℝ) (n : ℕ) (hp : 0 < h) (hs : h ≤ 1/2)
    (a b c : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    ClockPrivate.total h n (ClockPrivate.fixed h a) (ClockPrivate.fixed h b)
      (ClockPrivate.fixed h c) ≤ ClockEcho.past (1-(1-h)^n) (1-a) (1-b) (1-c) + 2*h := by
  set α := 1 - a
  set β := 1 - b
  set γ := 1 - c
  have hα0 : 0 ≤ α := by linarith
  have hα1 : α ≤ 1 := by linarith
  have hβ0 : 0 ≤ β := by linarith
  have hβ1 : β ≤ 1 := by linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : γ ≤ 1 := by linarith
  have hh0 : 0 ≤ h := by linarith
  have h1mh : 0 ≤ 1 - h := by linarith
  have h1mh1 : 1 - h ≤ 1 := by linarith
  set F := fun (j : ℕ) => ClockEcho.past (1 - (1 - h)^j) α β γ + 2 * h * (1 - (1 - h)^j)
  have h_step : ∀ j : ℕ, h * ClockPrivate.I (ClockPrivate.fixed h a) (ClockPrivate.fixed h b)
      (ClockPrivate.fixed h c) j ≤ F (j + 1) - F j := by
    intro j
    set z := 1 - (1 - h)^j
    have hz0 : 0 ≤ z := by
      have : (1 - h)^j ≤ 1 := pow_le_one₀ h1mh h1mh1
      linarith
    have hz1 : z ≤ 1 := by
      have : 0 ≤ (1 - h)^j := pow_nonneg h1mh j
      linarith
    have hz_next_eq : 1 - (1 - h)^(j + 1) = z + h * (1 - z) := by
      rw [pow_succ]
      dsimp [z]
      ring
    have hsa : (ClockPrivate.fixed h a).a j = 1 - z * α := by
      dsimp [ClockPrivate.fixed, ClockPrefix.line, z, α]
      ring
    have hsb : (ClockPrivate.fixed h a).b j = 1 - α := by
      dsimp [ClockPrivate.fixed, α]
      ring
    have hta : (ClockPrivate.fixed h b).a j = 1 - z * β := by
      dsimp [ClockPrivate.fixed, ClockPrefix.line, z, β]
      ring
    have htb : (ClockPrivate.fixed h b).b j = 1 - β := by
      dsimp [ClockPrivate.fixed, β]
      ring
    have hua : (ClockPrivate.fixed h c).a j = 1 - z * γ := by
      dsimp [ClockPrivate.fixed, ClockPrefix.line, z, γ]
      ring
    have hub : (ClockPrivate.fixed h c).b j = 1 - γ := by
      dsimp [ClockPrivate.fixed, γ]
      ring
    have hI : ClockPrivate.I (ClockPrivate.fixed h a) (ClockPrivate.fixed h b)
        (ClockPrivate.fixed h c) j =
        ClockPrivate.A (1 - z * β) (1 - β) (1 - z * γ) (1 - γ) * (1 - z * α) -
        ClockPrivate.B (1 - z * β) (1 - β) (1 - z * γ) (1 - γ) * (1 - α) := by
      dsimp [ClockPrivate.I]
      rw [hta, htb, hua, hub, hsa, hsb]
    have h_diff_eq := condorcet_clock_private_past_step_eq h z α β γ
    have h_nonneg := condorcet_clock_private_past_step_nonneg h z α β γ hh0 hz0 hz1 hα0 hα1 hβ0 hβ1 hγ0 hγ1
    have h_diff : h * (ClockPrivate.A (1 - z * β) (1 - β) (1 - z * γ) (1 - γ) * (1 - z * α) -
        ClockPrivate.B (1 - z * β) (1 - β) (1 - z * γ) (1 - γ) * (1 - α)) ≤
        (ClockEcho.past (z + h * (1 - z)) α β γ + 2 * h * (z + h * (1 - z))) -
        (ClockEcho.past z α β γ + 2 * h * z) := by
      linarith [h_diff_eq, h_nonneg]
    rw [hI]
    have hF_next : F (j + 1) = ClockEcho.past (z + h * (1 - z)) α β γ + 2 * h * (z + h * (1 - z)) := by
      dsimp [F]
      rw [hz_next_eq]
    have hF_curr : F j = ClockEcho.past z α β γ + 2 * h * z := by
      rfl
    rw [hF_next, hF_curr]
    exact h_diff
  have h_sum : ∑ j ∈ Finset.range n, h * ClockPrivate.I (ClockPrivate.fixed h a)
      (ClockPrivate.fixed h b) (ClockPrivate.fixed h c) j ≤
      ∑ j ∈ Finset.range n, (F (j + 1) - F j) :=
    Finset.sum_le_sum fun j _ => h_step j
  rw [Finset.sum_range_sub F n] at h_sum
  have hF0 : F 0 = 0 := by
    dsimp [F, ClockEcho.past]
    ring
  rw [hF0, sub_zero] at h_sum
  dsimp [ClockPrivate.total]
  refine le_trans h_sum ?_
  dsimp [F]
  have hzn : 1 - (1 - h)^n ≤ 1 := by
    have : 0 ≤ (1 - h)^n := pow_nonneg h1mh n
    linarith
  have : 2 * h * (1 - (1 - h)^n) ≤ 2 * h := by
    nlinarith
  linarith
