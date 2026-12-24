import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_variance_credit

Topic: social_choice   Node: 2a266db641aa

Provenance: helper lemma. OP-4157, IN-2719. See state/campaigns/condorcet_four_tools/clock_screen.md.

For survival x starting at one and decreased by h times v at each tick, let V be the variance budget starting at zero. If joint rate D and the increment of rV pay the cubic divided difference at the quadratic floor times mean readiness, up to r h² v per step, then integrated D plus the terminal payment and r h times total fast mass is at least .501694145832.
-/

private lemma condorcet_clock_variance_credit_step
    (n : ℕ) (h r : ℝ) (hp : 0 < h)
    (x v D V : ℕ → ℝ)
    (box : ∀ j ≤ n, 58/100 ≤ x j ∧ x j ≤ 1)
    (nn : ∀ j < n, 0 ≤ v j)
    (step : ∀ j < n, x (j+1) = x j - h*v j)
    (drift : ∀ j < n, let y := ClockRace.inactive (ClockRace.norm (x j))
      h*v j*(x j+y)*((x j)^2+y^2) ≤
        h*D j+r*(V (j+1)-V j) + r*h^2*v j)
    (j : ℕ) (hj : j < n) :
    ClockQuad.tail (ClockRace.norm (x j)) 1 - ClockQuad.tail (ClockRace.norm (x (j+1))) 1 ≤
      h*D j + r*(V (j+1)-V j) + r*h*(x j - x (j+1)) := by
  have Hpos : 0 < ClockQuad.H := by norm_num [ClockQuad.H]
  have Hne : ClockQuad.H ≠ 0 := ne_of_gt Hpos
  have Hval : ClockQuad.H = 21/50 := by norm_num [ClockQuad.H]
  set s := ClockRace.norm (x j) with hs_def
  set d := h*v j / ClockQuad.H with hd_def
  set u := 1 - (s + d) with hu_def
  have hxj := box j (le_of_lt hj)
  have hxnext := box (j+1) (Nat.succ_le_of_lt hj)
  have hx : 0 ≤ s := by
    rw [hs_def]; unfold ClockRace.norm
    exact div_nonneg (by linarith [hxj.2]) (le_of_lt Hpos)
  have hd : 0 ≤ d := by
    rw [hd_def]
    exact div_nonneg (mul_nonneg (le_of_lt hp) (nn j hj)) (le_of_lt Hpos)
  have hsd : s + d = (1 - x (j+1)) / ClockQuad.H := by
    rw [hs_def, hd_def]
    unfold ClockRace.norm
    rw [step j hj]
    field_simp [Hne]
    ring
  have hu : 0 ≤ u := by
    rw [hu_def]
    have : 1 - (s + d) = (ClockQuad.H - (1 - x (j+1))) / ClockQuad.H := by
      rw [hsd]; field_simp [Hne]
    rw [this]
    apply div_nonneg _ (le_of_lt Hpos)
    linarith [hxnext.1, Hval]
  have ht : s + d + u = 1 := by rw [hu_def]; ring
  have htan := ClockRace.tangent s d u hx hd hu
  dsimp only at htan
  rw [ht] at htan
  simp only [one_pow, one_mul, mul_one] at htan
  have ha : 1 - ClockQuad.H * s = x j := by
    rw [hs_def]; unfold ClockRace.norm; field_simp [Hne]; ring
  have hb : 1 - ClockQuad.H * s - ClockQuad.shape s 1 = ClockRace.inactive s := by
    unfold ClockRace.inactive ClockRace.state; ring
  have hHd : ClockQuad.H * d = h * v j := by
    rw [hd_def]; field_simp [Hne]
  have hsd' : s + d = ClockRace.norm (x (j+1)) := by
    rw [hsd]; unfold ClockRace.norm; ring
  rw [hb, ha, hHd, hsd'] at htan
  have hdr := drift j hj
  dsimp only at hdr
  have h1 : ClockQuad.tail s 1 - ClockQuad.tail (ClockRace.norm (x (j+1))) 1 ≤
      h*v j*(x j + ClockRace.inactive s)*((x j)^2 + (ClockRace.inactive s)^2) := by
    linarith
  have h2 : h*v j*(x j + ClockRace.inactive s)*((x j)^2 + (ClockRace.inactive s)^2) ≤
      h*D j + r*(V (j+1)-V j) + r*h^2*v j := hdr
  have hstepv : r*h^2*v j = r*h*(x j - x (j+1)) := by
    rw [step j hj]; ring
  rw [hs_def]
  linarith [h1, h2, hstepv]

theorem condorcet_clock_variance_credit (n : ℕ) (h r : ℝ) (hp : 0 < h) (rp : 0 ≤ r)
    (x v D V : ℕ → ℝ) (A : ℝ)
    (start : x 0 = 1) (init : V 0 = 0)
    (box : ∀ j ≤ n, 58/100 ≤ x j ∧ x j ≤ 1)
    (nn : ∀ j < n, 0 ≤ v j)
    (step : ∀ j < n, x (j+1) = x j - h*v j)
    (drift : ∀ j < n, let y := ClockRace.inactive (ClockRace.norm (x j))
      h*v j*(x j+y)*((x j)^2+y^2) ≤
        h*D j+r*(V (j+1)-V j) + r*h^2*v j)
    (final : x n^4+r*V n ≤ A) :
    (62711768229/125000000000 : ℝ) ≤
      (∑ j ∈ Finset.range n, h*D j) + A + r*h*(1-x n) := by
  let f : ℕ → ℝ := fun j => ClockQuad.tail (ClockRace.norm (x j)) 1
  have hstepall : ∀ j ∈ Finset.range n,
      f j - f (j+1) ≤ h*D j + r*(V (j+1)-V j) + r*h*(x j - x (j+1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    exact condorcet_clock_variance_credit_step n h r hp x v D V box nn step drift j hj
  have hsum := Finset.sum_le_sum hstepall
  rw [Finset.sum_range_sub' f n] at hsum
  have hR : ∑ j ∈ Finset.range n, (h*D j + r*(V (j+1)-V j) + r*h*(x j - x (j+1)))
      = (∑ j ∈ Finset.range n, h*D j) + r*V n + r*h*(1 - x n) := by
    have hsumExpr : ∑ j ∈ Finset.range n, (h*D j + r*(V (j+1)-V j) + r*h*(x j - x (j+1)))
        = (∑ j ∈ Finset.range n, h*D j)
          + ∑ j ∈ Finset.range n, r*(V (j+1)-V j)
          + ∑ j ∈ Finset.range n, r*h*(x j - x (j+1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    rw [hsumExpr]
    have hV : ∑ j ∈ Finset.range n, (V (j+1)-V j) = V n - V 0 := Finset.sum_range_sub V n
    have hX : ∑ j ∈ Finset.range n, (x j - x (j+1)) = x 0 - x n := Finset.sum_range_sub' x n
    have hV' : ∑ j ∈ Finset.range n, r*(V (j+1)-V j) = r*V n := by
      rw [← Finset.mul_sum, hV, init]; ring
    have hX' : ∑ j ∈ Finset.range n, r*h*(x j - x (j+1)) = r*h*(1 - x n) := by
      rw [← Finset.mul_sum, hX, start]
    rw [hV', hX']
  rw [hR] at hsum
  have Hpos : 0 < ClockQuad.H := by norm_num [ClockQuad.H]
  have Hne : ClockQuad.H ≠ 0 := ne_of_gt Hpos
  have Hval : ClockQuad.H = 21/50 := by norm_num [ClockQuad.H]
  have hxnbox := box n le_rfl
  set s := ClockRace.norm (x n) with hs_def
  have hs : 0 ≤ s := by
    rw [hs_def]; unfold ClockRace.norm
    exact div_nonneg (by linarith [hxnbox.2]) (le_of_lt Hpos)
  have hu : 0 ≤ 1 - s := by
    rw [hs_def]
    unfold ClockRace.norm
    have : 1 - (1 - x n) / ClockQuad.H = (ClockQuad.H - (1 - x n)) / ClockQuad.H := by
      field_simp [Hne]
    rw [this]
    apply div_nonneg _ (le_of_lt Hpos)
    linarith [hxnbox.1, Hval]
  have hterm := ClockRace.terminal s (1-s) hs hu
  have hss : s + (1 - s) = 1 := by ring
  have hsx : 1 - ClockQuad.H * s = x n := by
    rw [hs_def]; unfold ClockRace.norm; field_simp [Hne]; ring
  rw [hss, hsx] at hterm
  simp only [pow_three, mul_one] at hterm
  have hfn : f n ≤ x n ^ 4 := by
    rw [show f n = ClockQuad.tail s 1 by rw [hs_def]]
    exact hterm
  have hf0 : f 0 = 62711768229/125000000000 := by
    unfold f
    rw [start]
    unfold ClockRace.norm
    have h0 : (1 - (1:ℝ)) / ClockQuad.H = 0 := by ring
    rw [h0]
    norm_num [ClockQuad.tail]
  have hAn : x n ^ 4 ≤ A - r*V n := by linarith
  rw [hf0] at hsum
  linarith
