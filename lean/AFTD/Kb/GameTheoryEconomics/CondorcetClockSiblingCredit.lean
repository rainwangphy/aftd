import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSiblingPairPrice
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_sibling_credit

Topic: social_choice   Node: b56f26d24ead

Provenance: helper lemma. OP-4157, IN-2719, experiment 77202. A lower price for four copies under common information. See state/campaigns/condorcet_four_tools/clock_pair.md.

If survival x starts at one, stays between .58 and one and drops each tick by h times the mean readiness of conditionally identical columns, and the two readiness-weighted moment inequalities at x and its inactive floor hold at every tick, then the accumulated joint readiness of four conditionally independent copies times h plus the fourth power of final survival is at least .501694145832.
-/

theorem condorcet_clock_sibling_credit {Ω : Type*} [Fintype Ω]
    (n : ℕ) (h : ℝ) (hp : 0 < h)
    (w a b : ℕ → Ω → ℝ) (x y : ℕ → ℝ)
    (start : x 0 = 1)
    (bounds : ∀ j ≤ n, 58/100 ≤ x j ∧ x j ≤ 1)
    (floorEq : ∀ j < n, y j = ClockRace.inactive (ClockRace.norm (x j)))
    (nonneg : ∀ j < n, ∀ i, 0 ≤ w j i ∧ 0 ≤ b j i ∧ b j i ≤ a j i)
    (update : ∀ j < n, x (j+1) = x j - h * ∑ i, w j i * (a j i-b j i))
    (survival : ∀ j < n, 0 ≤ ∑ i, w j i * (a j i-b j i) * (a j i-x j))
    (pair : ∀ j < n, 0 ≤ ∑ i, w j i * (a j i-b j i) * (a j i+b j i-x j-y j)) :
    (62711768229/125000000000 : ℝ) ≤
      (∑ j ∈ Finset.range n, h * ∑ i, w j i * (a j i^4-b j i^4)) + x n ^ 4 := by
  let S : ℕ → ℝ := fun j => ∑ i, w j i * (a j i - b j i)
  let T : ℕ → ℝ := fun j => ∑ i, w j i * (a j i ^ 4 - b j i ^ 4)
  let r : ℕ → ℝ := fun j => ClockRace.norm (x j)
  have hS_nonneg : ∀ j < n, 0 ≤ S j := by
    intro j hj
    apply Finset.sum_nonneg
    intro i _
    have hi := nonneg j hj i
    exact mul_nonneg hi.1 (sub_nonneg.mpr hi.2.2)
  have hpair : ∀ j < n, S j * ((x j + y j) * (x j ^ 2 + y j ^ 2)) ≤ T j := by
    intro j hj
    have hb := bounds j (le_of_lt hj)
    have good := ClockRace.goodInput (x j) hb.1 hb.2
    have hy_nonneg : 0 ≤ y j := by rw [floorEq j hj]; exact good.1
    have hy_le : y j ≤ x j := by rw [floorEq j hj]; exact good.2
    exact condorcet_clock_sibling_pair_price (w j) (a j) (b j) (x j) (y j)
      hy_nonneg hy_le (nonneg j hj) (survival j hj) (pair j hj)
  have Hpos : 0 < ClockQuad.H := by norm_num [ClockQuad.H]
  have hr_nonneg : ∀ j ≤ n, 0 ≤ r j := by
    intro j hj
    have hb := bounds j hj
    dsimp [r, ClockRace.norm]
    apply div_nonneg _ Hpos.le
    linarith [hb.2]
  have hr_le_one : ∀ j ≤ n, r j ≤ 1 := by
    intro j hj
    have hb := bounds j hj
    dsimp [r, ClockRace.norm]
    rw [div_le_one₀ Hpos]
    norm_num [ClockQuad.H]
    linarith [hb.1]
  have hstep : ∀ j < n,
      ClockQuad.tail (r j) 1 - ClockQuad.tail (r (j + 1)) 1 ≤ h * T j := by
    intro j hj
    let d : ℝ := r (j + 1) - r j
    let v : ℝ := 1 - r (j + 1)
    have hHd : ClockQuad.H * d = h * S j := by
      dsimp [d, r, S]
      rw [ClockRace.norm, ClockRace.norm]
      rw [update j hj]
      norm_num [ClockQuad.H]
      ring
    have hS := hS_nonneg j hj
    have hd : 0 ≤ d := by
      have : 0 ≤ ClockQuad.H * d := by rw [hHd]; exact mul_nonneg hp.le hS
      nlinarith [Hpos, this]
    have hv : 0 ≤ v := by
      dsimp [v]
      have := hr_le_one (j + 1) (by omega)
      linarith
    have hrv : 0 ≤ r j := hr_nonneg j (le_of_lt hj)
    have ht := ClockRace.tangent (r j) d v hrv hd hv
    have ht_eq : r j + d + v = 1 := by dsimp [d, v]; ring
    rw [ht_eq] at ht
    dsimp only at ht
    have hstate : 1 - ClockQuad.H * r j = x j := by
      dsimp [r]
      simpa [ClockRace.state] using ClockRace.fact (x j)
    have hshape : x j - ClockQuad.shape (r j) 1 = y j := by
      rw [floorEq j hj]
      dsimp [ClockRace.inactive, r]
      rw [show ClockRace.state (ClockRace.norm (x j)) = x j from ClockRace.fact (x j)]
    rw [hstate] at ht
    simp only [mul_one, one_pow] at ht
    rw [hshape] at ht
    have hrd : r j + d = r (j + 1) := by dsimp [d]; ring
    rw [hrd] at ht
    have htan : ClockQuad.tail (r j) 1 - ClockQuad.tail (r (j + 1)) 1
        ≤ ClockQuad.H * d * ((x j + y j) * (x j ^ 2 + y j ^ 2)) := by
      linarith [ht]
    calc
      ClockQuad.tail (r j) 1 - ClockQuad.tail (r (j + 1)) 1
          ≤ ClockQuad.H * d * ((x j + y j) * (x j ^ 2 + y j ^ 2)) := htan
      _ = (h * S j) * ((x j + y j) * (x j ^ 2 + y j ^ 2)) := by rw [hHd]
      _ ≤ h * T j := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hpair j hj) hp.le
  have hsum : ClockQuad.tail (r 0) 1 - ClockQuad.tail (r n) 1 ≤
      ∑ j ∈ Finset.range n, h * T j := by
    calc
      ClockQuad.tail (r 0) 1 - ClockQuad.tail (r n) 1
          = ∑ j ∈ Finset.range n,
              (ClockQuad.tail (r j) 1 - ClockQuad.tail (r (j + 1)) 1) := by
            exact (Finset.sum_range_sub' (fun j => ClockQuad.tail (r j) 1) n).symm
      _ ≤ ∑ j ∈ Finset.range n, h * T j := by
            apply Finset.sum_le_sum
            intro j hj
            exact hstep j (Finset.mem_range.mp hj)
  have hterm : ClockQuad.tail (r n) 1 ≤ x n ^ 4 := by
    have hrn := hr_nonneg n le_rfl
    have hvn : 0 ≤ 1 - r n := by linarith [hr_le_one n le_rfl]
    have ht := ClockRace.terminal (r n) (1 - r n) hrn hvn
    have hsum1 : r n + (1 - r n) = 1 := by ring
    rw [hsum1] at ht
    have hstate : 1 - ClockQuad.H * r n = x n := by
      dsimp [r]
      simpa [ClockRace.state] using ClockRace.fact (x n)
    rw [hstate] at ht
    simpa using ht
  have hstart : ClockQuad.tail (r 0) 1 = 62711768229 / 125000000000 := by
    dsimp [r, ClockRace.norm]
    rw [start]
    norm_num [ClockQuad.tail]
  rw [hstart] at hsum
  change 62711768229 / 125000000000 ≤
    (∑ j ∈ Finset.range n, h * T j) + x n ^ 4
  linarith [hsum, hterm]
