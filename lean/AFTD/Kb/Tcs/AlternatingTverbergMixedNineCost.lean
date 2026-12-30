import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_mixed_nine_cost

Topic: combinatorics   Node: 890da4a4bfdd

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Experiments 91590, 91634, 91641 and 91643. See state/campaigns/op_4489_tolerance_additivity/sign-flow.md.

For four rows of nine real tests of nonpositive sum with strict negative sets 036, 368, 268 and 258, count changes of the positive indicators of the step-two pair and four-term sums with weights two and three. After the displayed endpoint correction the cost is at least 31.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4200

private theorem aftd_flow_exclusive {m n : ℤ} {a b : ℝ}
    (ha : m = if 0 < a then 1 else 0) (hb : n = if 0 < b then 1 else 0)
    (h : a+b ≤ 0) : m+n ≤ 1 := by
  rw [ha,hb]
  split_ifs <;> first | decide | exfalso; linarith

private theorem aftd_flow_incl {m n : ℤ} {a b : ℝ}
    (ha : m = if 0 < a then 1 else 0) (hb : n = if 0 < b then 1 else 0)
    (h : a ≤ b) : m ≤ n := by
  rw [ha,hb]
  split_ifs <;> first | decide | exfalso; linarith

private theorem aftd_flow_edge (a w u : ℤ) (h : |a| ≤ w) :
    a * u ≤ w * |u| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem aftd_flow_spare (a w u : ℤ) (h : |a| + 1 ≤ w) :
    a * u + |u| ≤ w * |u| := by
  calc
    _ ≤ |a * u| + |u| := by gcongr; exact le_abs_self _
    _ = (|a|+1)*|u| := by rw [abs_mul,add_mul,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- For four rows of nine real tests of nonpositive sum with strict negative sets 036, 368, 268 and 258, count changes of the positive indicators of the step-two pair and four-term sums with weights two and three. After the displayed endpoint correction the cost is at least 31. -/
theorem alternating_tverberg_mixed_nine_cost (f : Fin 4 → Fin 9 → ℝ)
    (ht : ∀ j, f j 0 + f j 1 + f j 2 + f j 3 + f j 4 + f j 5 + f j 6 + f j 7 + f j 8 ≤ 0)
    (h0 : f 0 0 < 0 ∧ 0 < f 0 1 ∧ 0 < f 0 2 ∧ f 0 3 < 0 ∧ 0 < f 0 4 ∧ 0 < f 0 5 ∧ f 0 6 < 0 ∧ 0 < f 0 7 ∧ 0 < f 0 8)
    (h1 : 0 < f 1 0 ∧ 0 < f 1 1 ∧ 0 < f 1 2 ∧ f 1 3 < 0 ∧ 0 < f 1 4 ∧ 0 < f 1 5 ∧ f 1 6 < 0 ∧ 0 < f 1 7 ∧ f 1 8 < 0)
    (h2 : 0 < f 2 0 ∧ 0 < f 2 1 ∧ f 2 2 < 0 ∧ 0 < f 2 3 ∧ 0 < f 2 4 ∧ 0 < f 2 5 ∧ f 2 6 < 0 ∧ 0 < f 2 7 ∧ f 2 8 < 0)
    (h3 : 0 < f 3 0 ∧ 0 < f 3 1 ∧ f 3 2 < 0 ∧ 0 < f 3 3 ∧ 0 < f 3 4 ∧ f 3 5 < 0 ∧ 0 < f 3 6 ∧ 0 < f 3 7 ∧ f 3 8 < 0)
    (x y : Fin 4 → Fin 9 → ℤ)
    (hx : ∀ j i, x j i = if 0 < f j i + f j (i+2) then 1 else 0)
    (hy : ∀ j i, y j i = if 0 < f j i + f j (i+2) + f j (i+4) + f j (i+6) then 1 else 0) :
    let cost (j k : Fin 4) := 2 * (|(x j 0 - x k 0)| + |(x j 1 - x k 1)| + |(x j 2 - x k 2)| + |(x j 3 - x k 3)| + |(x j 4 - x k 4)| + |(x j 5 - x k 5)| + |(x j 6 - x k 6)| + |(x j 7 - x k 7)| + |(x j 8 - x k 8)|) +
      3 * (|(y j 0 - y k 0)| + |(y j 1 - y k 1)| + |(y j 2 - y k 2)| + |(y j 3 - y k 3)| + |(y j 4 - y k 4)| + |(y j 5 - y k 5)| + |(y j 6 - y k 6)| + |(y j 7 - y k 7)| + |(y j 8 - y k 8)|)
    let potential (j : Fin 4) (a : Fin 9) := (-2) * x j (0+a) + (-2) * x j (1+a) + (-1) * x j (2+a) + 2 * x j (3+a) + 2 * x j (4+a) + (-2) * x j (5+a) + 2 * x j (6+a) + (-2) * x j (7+a) + (-1) * x j (8+a) + (-3) * y j (1+a) + 3 * y j (2+a) + (-3) * y j (3+a) + 3 * y j (4+a) + (-3) * y j (5+a) + 3 * y j (6+a) + (-3) * y j (7+a) + 3 * y j (8+a)
    31 ≤ cost 0 1 + cost 1 2 + cost 2 3 - potential 0 0 + potential 3 8 := by
  intro cost potential
  rcases h0 with ⟨p00,p01,p02,p03,p04,p05,p06,p07,p08⟩
  rcases h1 with ⟨p10,p11,p12,p13,p14,p15,p16,p17,p18⟩
  rcases h2 with ⟨p20,p21,p22,p23,p24,p25,p26,p27,p28⟩
  rcases h3 with ⟨p30,p31,p32,p33,p34,p35,p36,p37,p38⟩
  have s0_2 : x 0 2 = if 0 < (f 0 2 + f 0 4) then 1 else 0 := hx 0 2
  have s0_3 : x 0 3 = if 0 < (f 0 3 + f 0 5) then 1 else 0 := hx 0 3
  have s0_5 : x 0 5 = if 0 < (f 0 5 + f 0 7) then 1 else 0 := hx 0 5
  have s0_8 : x 0 8 = if 0 < (f 0 8 + f 0 1) then 1 else 0 := hx 0 8
  have s0_9 : y 0 0 = if 0 < (f 0 0 + f 0 2 + f 0 4 + f 0 6) then 1 else 0 := hy 0 0
  have e0_0 : x 0 2 = 1 := by
    rw [s0_2, if_pos (by linarith only [ht 0, p00, p01, p02, p03, p04, p05, p06, p07, p08])]
  have e0_1 : x 0 5 = 1 := by
    rw [s0_5, if_pos (by linarith only [ht 0, p00, p01, p02, p03, p04, p05, p06, p07, p08])]
  have e0_2 : x 0 8 = 1 := by
    rw [s0_8, if_pos (by linarith only [ht 0, p00, p01, p02, p03, p04, p05, p06, p07, p08])]
  have e0_3 := aftd_flow_exclusive s0_3 s0_9 (by linarith only [ht 0, p00, p01, p02, p03, p04, p05, p06, p07, p08])
  have s1_0 : x 1 0 = if 0 < (f 1 0 + f 1 2) then 1 else 0 := hx 1 0
  have s1_2 : x 1 2 = if 0 < (f 1 2 + f 1 4) then 1 else 0 := hx 1 2
  have s1_3 : x 1 3 = if 0 < (f 1 3 + f 1 5) then 1 else 0 := hx 1 3
  have s1_4 : x 1 4 = if 0 < (f 1 4 + f 1 6) then 1 else 0 := hx 1 4
  have s1_6 : x 1 6 = if 0 < (f 1 6 + f 1 8) then 1 else 0 := hx 1 6
  have s1_7 : x 1 7 = if 0 < (f 1 7 + f 1 0) then 1 else 0 := hx 1 7
  have s1_9 : y 1 0 = if 0 < (f 1 0 + f 1 2 + f 1 4 + f 1 6) then 1 else 0 := hy 1 0
  have s1_13 : y 1 4 = if 0 < (f 1 4 + f 1 6 + f 1 8 + f 1 1) then 1 else 0 := hy 1 4
  have s1_14 : y 1 5 = if 0 < (f 1 5 + f 1 7 + f 1 0 + f 1 2) then 1 else 0 := hy 1 5
  have s1_15 : y 1 6 = if 0 < (f 1 6 + f 1 8 + f 1 1 + f 1 3) then 1 else 0 := hy 1 6
  have s1_16 : y 1 7 = if 0 < (f 1 7 + f 1 0 + f 1 2 + f 1 4) then 1 else 0 := hy 1 7
  have s1_17 : y 1 8 = if 0 < (f 1 8 + f 1 1 + f 1 3 + f 1 5) then 1 else 0 := hy 1 8
  have e1_0 : x 1 0 = 1 := by
    rw [s1_0, if_pos (by linarith only [ht 1, p10, p11, p12, p13, p14, p15, p16, p17, p18])]
  have e1_1 : x 1 2 = 1 := by
    rw [s1_2, if_pos (by linarith only [ht 1, p10, p11, p12, p13, p14, p15, p16, p17, p18])]
  have e1_2 : x 1 6 = 0 := by
    rw [s1_6, if_neg (by linarith only [ht 1, p10, p11, p12, p13, p14, p15, p16, p17, p18])]
  have e1_3 : x 1 7 = 1 := by
    rw [s1_7, if_pos (by linarith only [ht 1, p10, p11, p12, p13, p14, p15, p16, p17, p18])]
  have e1_4 : y 1 5 = 1 := by
    rw [s1_14, if_pos (by linarith only [ht 1, p10, p11, p12, p13, p14, p15, p16, p17, p18])]
  have e1_5 : y 1 6 = 0 := by
    rw [s1_15, if_neg (by linarith only [ht 1, p10, p11, p12, p13, p14, p15, p16, p17, p18])]
  have e1_6 : y 1 7 = 1 := by
    rw [s1_16, if_pos (by linarith only [ht 1, p10, p11, p12, p13, p14, p15, p16, p17, p18])]
  have e1_7 := aftd_flow_exclusive s1_3 s1_13 (by linarith only [ht 1, p10, p11, p12, p13, p14, p15, p16, p17, p18])
  have e1_8 := aftd_flow_exclusive s1_4 s1_17 (by linarith only [ht 1, p10, p11, p12, p13, p14, p15, p16, p17, p18])
  have e1_9 := aftd_flow_incl s1_4 s1_9 (by linarith only [ht 1, p10, p11, p12, p13, p14, p15, p16, p17, p18])
  have s2_0 : x 2 0 = if 0 < (f 2 0 + f 2 2) then 1 else 0 := hx 2 0
  have s2_1 : x 2 1 = if 0 < (f 2 1 + f 2 3) then 1 else 0 := hx 2 1
  have s2_3 : x 2 3 = if 0 < (f 2 3 + f 2 5) then 1 else 0 := hx 2 3
  have s2_5 : x 2 5 = if 0 < (f 2 5 + f 2 7) then 1 else 0 := hx 2 5
  have s2_6 : x 2 6 = if 0 < (f 2 6 + f 2 8) then 1 else 0 := hx 2 6
  have s2_8 : x 2 8 = if 0 < (f 2 8 + f 2 1) then 1 else 0 := hx 2 8
  have s2_9 : y 2 0 = if 0 < (f 2 0 + f 2 2 + f 2 4 + f 2 6) then 1 else 0 := hy 2 0
  have s2_10 : y 2 1 = if 0 < (f 2 1 + f 2 3 + f 2 5 + f 2 7) then 1 else 0 := hy 2 1
  have s2_11 : y 2 2 = if 0 < (f 2 2 + f 2 4 + f 2 6 + f 2 8) then 1 else 0 := hy 2 2
  have s2_12 : y 2 3 = if 0 < (f 2 3 + f 2 5 + f 2 7 + f 2 0) then 1 else 0 := hy 2 3
  have s2_13 : y 2 4 = if 0 < (f 2 4 + f 2 6 + f 2 8 + f 2 1) then 1 else 0 := hy 2 4
  have s2_17 : y 2 8 = if 0 < (f 2 8 + f 2 1 + f 2 3 + f 2 5) then 1 else 0 := hy 2 8
  have e2_0 : x 2 1 = 1 := by
    rw [s2_1, if_pos (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])]
  have e2_1 : x 2 3 = 1 := by
    rw [s2_3, if_pos (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])]
  have e2_2 : x 2 5 = 1 := by
    rw [s2_5, if_pos (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])]
  have e2_3 : x 2 6 = 0 := by
    rw [s2_6, if_neg (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])]
  have e2_4 : y 2 1 = 1 := by
    rw [s2_10, if_pos (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])]
  have e2_5 : y 2 2 = 0 := by
    rw [s2_11, if_neg (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])]
  have e2_6 : y 2 3 = 1 := by
    rw [s2_12, if_pos (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])]
  have e2_7 := aftd_flow_exclusive s2_0 s2_13 (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])
  have e2_8 := aftd_flow_exclusive s2_8 s2_9 (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])
  have e2_9 := aftd_flow_exclusive s2_9 s2_17 (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])
  have e2_10 := aftd_flow_incl s2_8 s2_17 (by linarith only [ht 2, p20, p21, p22, p23, p24, p25, p26, p27, p28])
  have s3_0 : x 3 0 = if 0 < (f 3 0 + f 3 2) then 1 else 0 := hx 3 0
  have s3_17 : y 3 8 = if 0 < (f 3 8 + f 3 1 + f 3 3 + f 3 5) then 1 else 0 := hy 3 8
  have e3_0 := aftd_flow_exclusive s3_0 s3_17 (by linarith only [ht 3, p30, p31, p32, p33, p34, p35, p36, p37, p38])
  have bit : y 0 0 = 0 ∨ y 0 0 = 1 := by rw [s0_9]; split <;> simp
  have b0 : potential 0 0 = (-2) * x 0 0 + (-2) * x 0 1 + (-1) * x 0 2 + 2 * x 0 3 + 2 * x 0 4 + (-2) * x 0 5 + 2 * x 0 6 + (-2) * x 0 7 + (-1) * x 0 8 + (-3) * y 0 1 + 3 * y 0 2 + (-3) * y 0 3 + 3 * y 0 4 + (-3) * y 0 5 + 3 * y 0 6 + (-3) * y 0 7 + 3 * y 0 8 := by rfl
  have b3 : potential 3 8 = (-2) * x 3 8 + (-2) * x 3 0 + (-1) * x 3 1 + 2 * x 3 2 + 2 * x 3 3 + (-2) * x 3 4 + 2 * x 3 5 + (-2) * x 3 6 + (-1) * x 3 7 + (-3) * y 3 0 + 3 * y 3 1 + (-3) * y 3 2 + 3 * y 3 3 + (-3) * y 3 4 + 3 * y 3 5 + (-3) * y 3 6 + 3 * y 3 7 := by rfl
  rw [b0,b3]
  have edge0 : (-4) * (x 0 0 - x 1 0) + (-4) * (x 0 1 - x 1 1) + 2 * (x 0 2 - x 1 2) + 2 * (x 0 3 - x 1 3) + 4 * (x 0 4 - x 1 4) + 2 * (x 0 5 - x 1 5) + 4 * (x 0 6 - x 1 6) + (-4) * (x 0 7 - x 1 7) + 4 * (x 0 8 - x 1 8) + (-2) * (y 0 0 - y 1 0) + (-6) * (y 0 1 - y 1 1) + 6 * (y 0 2 - y 1 2) + (-6) * (y 0 3 - y 1 3) + 6 * (y 0 4 - y 1 4) + (-6) * (y 0 5 - y 1 5) + 6 * (y 0 6 - y 1 6) + (-6) * (y 0 7 - y 1 7) + 6 * (y 0 8 - y 1 8) + |(x 0 3 - x 1 3)| + |(y 0 0 - y 1 0)| ≤ 2 * cost 0 1 := by
    dsimp only [cost]
    linarith only [
      aftd_flow_edge (-4) 4 (x 0 0 - x 1 0) (by decide),
      aftd_flow_edge (-4) 4 (x 0 1 - x 1 1) (by decide),
      aftd_flow_edge 2 4 (x 0 2 - x 1 2) (by decide),
      aftd_flow_spare 2 4 (x 0 3 - x 1 3) (by decide),
      aftd_flow_edge 4 4 (x 0 4 - x 1 4) (by decide),
      aftd_flow_edge 2 4 (x 0 5 - x 1 5) (by decide),
      aftd_flow_edge 4 4 (x 0 6 - x 1 6) (by decide),
      aftd_flow_edge (-4) 4 (x 0 7 - x 1 7) (by decide),
      aftd_flow_edge 4 4 (x 0 8 - x 1 8) (by decide),
      aftd_flow_spare (-2) 6 (y 0 0 - y 1 0) (by decide),
      aftd_flow_edge (-6) 6 (y 0 1 - y 1 1) (by decide),
      aftd_flow_edge 6 6 (y 0 2 - y 1 2) (by decide),
      aftd_flow_edge (-6) 6 (y 0 3 - y 1 3) (by decide),
      aftd_flow_edge 6 6 (y 0 4 - y 1 4) (by decide),
      aftd_flow_edge (-6) 6 (y 0 5 - y 1 5) (by decide),
      aftd_flow_edge 6 6 (y 0 6 - y 1 6) (by decide),
      aftd_flow_edge (-6) 6 (y 0 7 - y 1 7) (by decide),
      aftd_flow_edge 6 6 (y 0 8 - y 1 8) (by decide)]
  have ab0_3 := le_abs_self (x 0 3 - x 1 3)
  have ba0_3 := neg_le_abs (x 0 3 - x 1 3)
  have ab0_9 := le_abs_self (y 0 0 - y 1 0)
  have ba0_9 := neg_le_abs (y 0 0 - y 1 0)
  have edge1 : 4 * (x 1 0 - x 2 0) + (-4) * (x 1 1 - x 2 1) + 4 * (x 1 2 - x 2 2) + (-4) * (x 1 3 - x 2 3) + (-4) * (x 1 4 - x 2 4) + 2 * (x 1 5 - x 2 5) + (-2) * (x 1 6 - x 2 6) + (-2) * (x 1 7 - x 2 7) + 4 * (x 1 8 - x 2 8) + (-1) * (y 1 0 - y 2 0) + (-6) * (y 1 1 - y 2 1) + 6 * (y 1 2 - y 2 2) + (-6) * (y 1 3 - y 2 3) + 6 * (y 1 5 - y 2 5) + (-6) * (y 1 6 - y 2 6) + 6 * (y 1 7 - y 2 7) + (-1) * (y 1 8 - y 2 8) + |(y 1 0 - y 2 0)| + |(y 1 4 - y 2 4)| ≤ 2 * cost 1 2 := by
    dsimp only [cost]
    linarith only [
      aftd_flow_edge 4 4 (x 1 0 - x 2 0) (by decide),
      aftd_flow_edge (-4) 4 (x 1 1 - x 2 1) (by decide),
      aftd_flow_edge 4 4 (x 1 2 - x 2 2) (by decide),
      aftd_flow_edge (-4) 4 (x 1 3 - x 2 3) (by decide),
      aftd_flow_edge (-4) 4 (x 1 4 - x 2 4) (by decide),
      aftd_flow_edge 2 4 (x 1 5 - x 2 5) (by decide),
      aftd_flow_edge (-2) 4 (x 1 6 - x 2 6) (by decide),
      aftd_flow_edge (-2) 4 (x 1 7 - x 2 7) (by decide),
      aftd_flow_edge 4 4 (x 1 8 - x 2 8) (by decide),
      aftd_flow_spare (-1) 6 (y 1 0 - y 2 0) (by decide),
      aftd_flow_edge (-6) 6 (y 1 1 - y 2 1) (by decide),
      aftd_flow_edge 6 6 (y 1 2 - y 2 2) (by decide),
      aftd_flow_edge (-6) 6 (y 1 3 - y 2 3) (by decide),
      aftd_flow_spare 0 6 (y 1 4 - y 2 4) (by decide),
      aftd_flow_edge 6 6 (y 1 5 - y 2 5) (by decide),
      aftd_flow_edge (-6) 6 (y 1 6 - y 2 6) (by decide),
      aftd_flow_edge 6 6 (y 1 7 - y 2 7) (by decide),
      aftd_flow_edge (-1) 6 (y 1 8 - y 2 8) (by decide)]
  have ab1_9 := le_abs_self (y 1 0 - y 2 0)
  have ba1_9 := neg_le_abs (y 1 0 - y 2 0)
  have ab1_13 := le_abs_self (y 1 4 - y 2 4)
  have ba1_13 := neg_le_abs (y 1 4 - y 2 4)
  have edge2 : (-2) * (x 2 0 - x 3 0) + (-2) * (x 2 1 - x 3 1) + 4 * (x 2 2 - x 3 2) + 4 * (x 2 3 - x 3 3) + (-4) * (x 2 4 - x 3 4) + 4 * (x 2 5 - x 3 5) + (-4) * (x 2 6 - x 3 6) + (-2) * (x 2 7 - x 3 7) + (-4) * (x 2 8 - x 3 8) + (-6) * (y 2 0 - y 3 0) + 6 * (y 2 1 - y 3 1) + (-6) * (y 2 2 - y 3 2) + 6 * (y 2 3 - y 3 3) + (-6) * (y 2 4 - y 3 4) + 6 * (y 2 5 - y 3 5) + (-6) * (y 2 6 - y 3 6) + 6 * (y 2 7 - y 3 7) + 2 * (y 2 8 - y 3 8) + |(x 2 0 - x 3 0)| + |(y 2 8 - y 3 8)| ≤ 2 * cost 2 3 := by
    dsimp only [cost]
    linarith only [
      aftd_flow_spare (-2) 4 (x 2 0 - x 3 0) (by decide),
      aftd_flow_edge (-2) 4 (x 2 1 - x 3 1) (by decide),
      aftd_flow_edge 4 4 (x 2 2 - x 3 2) (by decide),
      aftd_flow_edge 4 4 (x 2 3 - x 3 3) (by decide),
      aftd_flow_edge (-4) 4 (x 2 4 - x 3 4) (by decide),
      aftd_flow_edge 4 4 (x 2 5 - x 3 5) (by decide),
      aftd_flow_edge (-4) 4 (x 2 6 - x 3 6) (by decide),
      aftd_flow_edge (-2) 4 (x 2 7 - x 3 7) (by decide),
      aftd_flow_edge (-4) 4 (x 2 8 - x 3 8) (by decide),
      aftd_flow_edge (-6) 6 (y 2 0 - y 3 0) (by decide),
      aftd_flow_edge 6 6 (y 2 1 - y 3 1) (by decide),
      aftd_flow_edge (-6) 6 (y 2 2 - y 3 2) (by decide),
      aftd_flow_edge 6 6 (y 2 3 - y 3 3) (by decide),
      aftd_flow_edge (-6) 6 (y 2 4 - y 3 4) (by decide),
      aftd_flow_edge 6 6 (y 2 5 - y 3 5) (by decide),
      aftd_flow_edge (-6) 6 (y 2 6 - y 3 6) (by decide),
      aftd_flow_edge 6 6 (y 2 7 - y 3 7) (by decide),
      aftd_flow_spare 2 6 (y 2 8 - y 3 8) (by decide)]
  have ab2_0 := le_abs_self (x 2 0 - x 3 0)
  have ba2_0 := neg_le_abs (x 2 0 - x 3 0)
  have ab2_17 := le_abs_self (y 2 8 - y 3 8)
  have ba2_17 := neg_le_abs (y 2 8 - y 3 8)
  clear s0_2 s0_3 s0_5 s0_8 s0_9 s1_0 s1_2 s1_3 s1_4 s1_6 s1_7 s1_9 s1_13 s1_14 s1_15 s1_16 s1_17 s2_0 s2_1 s2_3 s2_5 s2_6 s2_8 s2_9 s2_10 s2_11 s2_12 s2_13 s2_17 s3_0 s3_17 p00 p01 p02 p03 p04 p05 p06 p07 p08 p10 p11 p12 p13 p14 p15 p16 p17 p18 p20 p21 p22 p23 p24 p25 p26 p27 p28 p30 p31 p32 p33 p34 p35 p36 p37 p38 ht hx hy f
  omega
