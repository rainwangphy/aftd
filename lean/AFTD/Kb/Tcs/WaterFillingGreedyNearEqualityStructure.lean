import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingGreedySlackTwoCases
import AFTD.Kb.Tcs.WaterFillingTwoLevelResidualMass

/-!
# water_filling_greedy_near_equality_structure

Topic: approximation   Node: a8dcbb10f0e1

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

After normalizing the minimum greedy load to one, small total slack forces a specific fraction of last jobs to be long. The other jobs carry nearly unit mean work and negligible squared length per machine.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_greedy_near_equality_structure_indicator_slack (x l : ℝ) (hx : 0 ≤ x) (hxl : x ≤ l)
    (D : ℝ) (lo : l < 2 → l^2 ≤ 100*D)
    (hi : 2 ≤ l → (l-(1+Real.sqrt 2))^2/3 + (l-x)^2/4 ≤ D) :
    let u : ℝ := if 2 ≤ l then l else 0
    let a : ℝ := if 2 ≤ l then 1 else 0
    let err := 10000000*D + 1/1000
    0 ≤ D ∧ l^2-u^2 ≤ 100*D ∧
    |u-(1+Real.sqrt 2)*a| ≤ err ∧ |x-u| ≤ err ∧
    1+2*u+u^2 - (1+x)^2 ≤ err := by
  have v2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have vh : Real.sqrt 2 ≤ 3/2 := by nlinarith
  by_cases h : 2 ≤ l
  · simp only [h, if_true, mul_one, sub_self]
    have hhi := hi h
    have hl : (l-(1+Real.sqrt 2))^2 ≤ 3*D := by nlinarith [sq_nonneg (l-x)]
    have hu : (l-x)^2 ≤ 4*D := by nlinarith [sq_nonneg (l-(1+Real.sqrt 2))]
    have h0 : 0 ≤ D := by nlinarith [sq_nonneg (l-x)]
    refine ⟨h0, by linarith, abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, ?_⟩
    · nlinarith [sq_nonneg (1000*(l-(1+Real.sqrt 2))+1)]
    · nlinarith [sq_nonneg (1000*(l-(1+Real.sqrt 2))-1)]
    · nlinarith [sq_nonneg (1000*(l-x)-1)]
    · linarith
    · have hcross := sq_nonneg ((l-x)-(l-(1+Real.sqrt 2)))
      have hlin : 7*(l-x) ≤ 1000000*D+1/1000 := by
        nlinarith [sq_nonneg (10000*(l-x)-1)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxl) (show 0 ≤ 3-2*Real.sqrt 2 by linarith)]
  · simp only [h, if_false, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, abs_zero, add_zero]
    have hlo := lo (lt_of_not_ge h)
    have h0 : 0 ≤ D := by nlinarith [sq_nonneg l]
    have hl : 0 ≤ l := hx.trans hxl
    have hu : x^2 ≤ l^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxl) (add_nonneg hl hx)]
    rw [abs_of_nonneg hx]
    refine ⟨h0, hlo, by linarith, ?_, ?_⟩
    · nlinarith [sq_nonneg (1000*x-1)]
    · nlinarith [sq_nonneg x]
private theorem water_filling_greedy_near_equality_structure_abs_mean {ι : Type*} [Fintype ι] [Nonempty ι]
    (a d : ι → ℝ) (c e : ℝ) (h : ∀ i, |a i| ≤ c*d i+e) :
    |𝔼 i, a i| ≤ c*(𝔼 i, d i)+e := by
  calc
    _ ≤ 𝔼 i, |a i| := abs_expect_le _ _
    _ ≤ 𝔼 i, (c*d i+e) := expect_le_expect (fun i _ => h i)
    _ = _ := by rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]

theorem water_filling_greedy_near_equality_structure {ι : Type*} [Fintype ι] [Nonempty ι]
    (x l : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hxl : ∀ i, x i ≤ l i)
    (Q g : ℝ) (hQ : (𝔼 i, l i^2) ≤ Q)
    (hg : ∀ v : ℝ, 0 ≤ v → 2*v*(𝔼 i, (1+x i)) - v^2 +
        (𝔼 i, (max (l i-v) 0)^2) ≤ g)
    (hsharp : ((1+Real.sqrt 2)/2)*(g+Q) - ((𝔼 i, (1+x i)^2)+Q) ≤ 1/10^16) :
    let u := fun i => if 2 ≤ l i then l i else 0
    let q := 𝔼 i, (if 2 ≤ l i then (1:ℝ) else 0)
    let T := 𝔼 i, (1+x i)
    let B := 𝔼 i, u i
    let Z := 𝔼 i, u i^2
    28/100 ≤ q ∧ q ≤ 30/100 ∧ T ≤ 7/4 ∧
      |T-B-1| ≤ 1/500 ∧ |B-(1+Real.sqrt 2)*q| ≤ 1/500 ∧
      Q-Z ≤ 1/10^12 ∧ 1+2*B+Z-1/500 ≤ 𝔼 i, (1+x i)^2 := by
  let v := Real.sqrt 2
  let r := (1+v)/2
  let u := fun i => if 2 ≤ l i then l i else 0
  let a := fun i => if 2 ≤ l i then (1:ℝ) else 0
  let q := 𝔼 i, a i
  let T := 𝔼 i, (1+x i)
  let E := 𝔼 i, (1+x i)^2
  let B := 𝔼 i, u i
  let Z := 𝔼 i, u i^2
  let L2 := 𝔼 i, l i^2
  let D := fun i => x i*(v-x i)+(v-1)/2*l i^2+(v+1)/2*(max (l i-v) 0)^2
  let avg := 𝔼 i, D i
  let H := 2*v*T-v^2+(𝔼 i, (max (l i-v) 0)^2)
  have v2 : v^2 = 2 := Real.sq_sqrt (by norm_num)
  have v0 : 0 ≤ v := Real.sqrt_nonneg _
  have vlo : 1414/1000 ≤ v := by nlinarith
  have vhi : v ≤ 1415/1000 := by nlinarith
  have hr : 6/5 ≤ r := by dsimp [r]; linarith
  have hlocal (i : ι) := water_filling_greedy_slack_two_cases (x i) (l i) (hx i) (hxl i)
  have row (i : ι) := water_filling_greedy_near_equality_structure_indicator_slack (x i) (l i) (hx i) (hxl i) (D i) (hlocal i).1 (hlocal i).2
  have havgn : 0 ≤ avg := expect_nonneg (fun i _ => (row i).1)
  have hd : H ≤ g := hg v v0
  have hid : avg = r*H+(r-1)*L2-E := by
    have eq (i : ι) : D i = r*(2*v*(1+x i)-v^2+(max (l i-v) 0)^2) +
        (r-1)*l i^2-(1+x i)^2 := by
      dsimp [D,r]
      linear_combination (v/2 - x i - 1/2) * v2
    dsimp only [avg,H,T,L2,E]
    simp_rw [eq]
    simp only [expect_sub_distrib,expect_add_distrib, ← mul_expect, Fintype.expect_const]
  change r*(g+Q)-(E+Q) ≤ _ at hsharp
  change L2 ≤ Q at hQ
  have hs : avg + (r-1)*(Q-L2) + r*(g-H) ≤ 1/10^16 := by linarith only [hsharp,hid]
  have hn₁ := mul_nonneg (show 0 ≤ r-1 by linarith) (sub_nonneg.mpr hQ)
  have hn₂ := mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hd)
  have havg : avg ≤ 1/10^16 := by linarith only [hs,hn₁,hn₂]
  have hDQ : Q-L2 ≤ 5/10^16 := by
    linarith only [hs,havgn,hn₂,mul_nonneg (show 0 ≤ r-1-1/5 by linarith only [hr]) (sub_nonneg.mpr hQ)]
  have hDH : g-H ≤ 1/10^16 := by
    linarith only [hs,havgn,hn₁,mul_nonneg (show 0 ≤ r-1 by linarith only [hr]) (sub_nonneg.mpr hd)]
  have hlz : L2-Z ≤ 100*avg := by
    dsimp only [L2,Z,avg]
    rw [← expect_sub_distrib, mul_expect]
    exact expect_le_expect (fun i _ => (row i).2.1)
  have hB : |B-(1+v)*q| ≤ 1/500 := by
    have hh := water_filling_greedy_near_equality_structure_abs_mean (fun i => u i-(1+v)*a i) D 10000000 (1/1000) (fun i => (row i).2.2.1)
    simp only [expect_sub_distrib, ← mul_expect] at hh
    change |B-(1+v)*q| ≤ 10000000*avg+1/1000 at hh
    linarith only [hh,havg]
  have hT : |T-B-1| ≤ 1/500 := by
    have hh := water_filling_greedy_near_equality_structure_abs_mean (fun i => x i-u i) D 10000000 (1/1000) (fun i => (row i).2.2.2.1)
    have heq : T-B-1 = 𝔼 i, (x i-u i) := by
      simp only [T,B,expect_add_distrib,expect_sub_distrib,Fintype.expect_const]; ring
    rw [heq]
    change |𝔼 i, (x i-u i)| ≤ 10000000*avg+1/1000 at hh
    linarith only [hh,havg]
  have hE : 1+2*B+Z-1/500 ≤ E := by
    have hh := expect_le_expect (s := univ) (fun i _ => (row i).2.2.2.2)
    change (𝔼 i, (1+2*u i+u i^2-(1+x i)^2)) ≤ 𝔼 i, (10000000*D i+1/1000) at hh
    simp only [expect_sub_distrib,expect_add_distrib,← mul_expect,Fintype.expect_const] at hh
    change 1+2*B+Z-E ≤ 10000000*avg+1/1000 at hh
    linarith only [hh,havg]
  have hq0 : 0 ≤ q := expect_nonneg (fun i _ => by dsimp [a]; split <;> norm_num)
  have hq1 : q ≤ 1 := expect_le univ_nonempty (fun i _ => by dsimp [a]; split <;> norm_num)
  let Hbig := fun z : ℝ => 2*z*(T-B)-(1-q)*z^2+Z
  have expand (z : ℝ) : Hbig z = 2*z*T-z^2+(𝔼 i, (u i^2-2*z*u i+z^2*a i)) := by
    simp only [Hbig,B,Z,q,expect_add_distrib,expect_sub_distrib,← mul_expect]; ring
  have hbound (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 2) : Hbig z ≤ g := by
    refine le_trans ?_ (hg z hz)
    rw [expand]
    refine add_le_add le_rfl ?_
    apply expect_le_expect
    intro i _
    dsimp only [u,a]
    split_ifs with high
    · rw [max_eq_left (by linarith only [high,hz'])]
      linarith only
    · linarith only [sq_nonneg (max (l i-z) 0)]
  have hdiff : H-Hbig v ≤ L2-Z := by
    rw [expand]
    dsimp only [H,L2,Z]
    have hrow (i : ι) : (max (l i-v) 0)^2 -
        (u i^2-2*v*u i+v^2*a i) ≤ l i^2-u i^2 := by
      dsimp only [u,a]
      split_ifs with high
      · rw [max_eq_left (by linarith only [high,vhi])]
        linarith only
      · rcases le_total (l i) v with h | h
        · rw [max_eq_right (sub_nonpos.mpr h)]
          linarith only [sq_nonneg (l i)]
        · rw [max_eq_left (sub_nonneg.mpr h)]
          linarith only [mul_nonneg v0 (sub_nonneg.mpr h),sq_nonneg v]
    have hh := expect_le_expect (s := univ) (fun i _ => hrow i)
    simp only [expect_sub_distrib] at hh ⊢
    linarith only [hh]
  have hloc := water_filling_two_level_residual_mass v (1/100) T B q 1 g Z
      (by norm_num) (hbound (v-1/100) (by linarith) (by linarith))
      (hbound (v+1/100) (by linarith) (by linarith))
  change 2*(1/100)*|T-B-v*(1-q)| ≤ g-Hbig v+(1-q)*(1/100)^2 at hloc
  have hbal : |T-B-v*(1-q)| ≤ 6/1000 := by linarith only [hloc,hDH,hdiff,hlz,havg,hq0]
  have hmass := abs_le.mp hT
  have hb := abs_le.mp hB
  have hsmall := abs_le.mp hbal
  have qlo : 28/100 ≤ q := by
    linarith only [hmass.2,hsmall.1,mul_nonneg (sub_nonneg.mpr vlo) (sub_nonneg.mpr hq1)]
  have qhi : q ≤ 30/100 := by
    linarith only [hmass.1,hsmall.2,mul_nonneg (sub_nonneg.mpr vhi) (sub_nonneg.mpr hq1)]
  refine ⟨qlo, qhi, ?_, hT, hB, ?_, hE⟩
  · change T ≤ 7/4
    linarith only [hmass.2,hb.2,qhi,mul_nonneg (sub_nonneg.mpr vhi) hq0]
  · change Q-Z ≤ _
    linarith only [hDQ,hlz,havg]
