import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingGreedySlackTwoCases

/-!
# water_filling_normalized_greedy_energy_bound

Topic: approximation   Node: 12643374ea43

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

The normalized ordinary greedy energy bound requires only nonnegative excess loads, a distinct-last-job square budget, and one water-level bound.
-/

open Finset
open scoped BigOperators Pointwise

theorem water_filling_normalized_greedy_energy_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (x l : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hxl : ∀ i, x i ≤ l i)
    (Q g : ℝ) (hQ : (𝔼 i, l i^2) ≤ Q)
    (hg : 2*(Real.sqrt 2)*(𝔼 i, (1+x i)) - (Real.sqrt 2)^2 +
        (𝔼 i, (max (l i-Real.sqrt 2) 0)^2) ≤ g) :
    Q+(𝔼 i, (1+x i)^2) ≤ (1+Real.sqrt 2)/2*(Q+g) := by
  let v := Real.sqrt 2
  let r := (1+v)/2
  have v2 : v^2 = 2 := Real.sq_sqrt (by norm_num)
  have hv : 1 ≤ v := by have := Real.sqrt_nonneg (2:ℝ); dsimp [v] at *; nlinarith
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have loc (i : ι) : (1+x i)^2 ≤ r*(2*v*(1+x i)-v^2+(max (l i-v) 0)^2)+(r-1)*l i^2 := by
    let D := x i*(v-x i)+(v-1)/2*l i^2+(v+1)/2*(max (l i-v) 0)^2
    have h := water_filling_greedy_slack_two_cases (x i) (l i) (hx i) (hxl i)
    have h0 : 0 ≤ D := by
      rcases lt_or_ge (l i) 2 with a|a
      · have h1 : l i^2 ≤ 100*D := h.1 a
        nlinarith [sq_nonneg (l i)]
      · have h1 : (l i-(1+v))^2/3 + (l i-x i)^2/4 ≤ D := h.2 a
        nlinarith [sq_nonneg (l i-(1+v)),sq_nonneg (l i-x i)]
    have hid : D = r*(2*v*(1+x i)-v^2+(max (l i-v) 0)^2)+(r-1)*l i^2-(1+x i)^2 := by
      dsimp only [D,r]
      linear_combination (v/2-x i-1/2)*v2
    linarith
  have summed := expect_le_expect (s := univ) (fun i _ => loc i)
  simp only [expect_add_distrib,expect_sub_distrib,← mul_expect,Fintype.expect_const] at summed
  change _ ≤ r*(Q+g)
  change 2*v*(𝔼 i, (1+x i))-v^2+(𝔼 i,(max (l i-v) 0)^2) ≤ g at hg
  simp only [expect_add_distrib,Fintype.expect_const] at hg
  linarith only [summed, mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr hr),
    mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ r)]
