import AFTD.Prelude
import AFTD.Kb.Physics.CradleQuadraticWavePhase

/-!
# cradle_arcsine_slope_control

Topic: classical_mechanics   Node: b8a2e7bfc3bd

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Rationalize the change in the reciprocal square root and bound the denominator uniformly on the half interval. Sum with positive weights.

For a sequence a with entries in [1/4,1] up to n terms and each prefix length i≤n, the phase Pᵢ(x)=∑ 2 arcsin(aⱼx) has derivative Dᵢ(x)=∑ 2aⱼ/√(1−(aⱼx)²) on [0,1/2]. The initial slope lies between i/2 and 2i. Its increase at x lies between Dᵢ(0)x²/32 and 2Dᵢ(0)x². The absolute difference at x and y is at most 4Dᵢ(0)|x²−y²|.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleSlope
open Real

noncomputable def factor (a x : ℝ) := 1 / Real.sqrt (1-(a*x)^2)

theorem root {a x : ℝ} (ha : 1/4 ≤ a) (sa : a ≤ 1)
    (px : 0 ≤ x) (sx : x ≤ 1/2) :
    1/2 ≤ Real.sqrt (1-(a*x)^2) ∧ Real.sqrt (1-(a*x)^2) ≤ 1 ∧
      Real.sqrt (1-(a*x)^2)^2 = 1-(a*x)^2 := by
  have q : a*x ≤ 1/2 := by nlinarith
  have r : 0 ≤ a*x := by positivity
  have t : 1/4 ≤ 1-(a*x)^2 := by nlinarith
  have e := Real.sq_sqrt (show 0 ≤ 1-(a*x)^2 by linarith)
  exact ⟨le_of_sq_le_sq (by rw [e]; linarith) (by positivity),
    Real.sqrt_le_one.mpr (by nlinarith),e⟩

theorem excess {a x : ℝ} (ha : 1/4 ≤ a) (sa : a ≤ 1)
    (px : 0 ≤ x) (sx : x ≤ 1/2) :
    x^2/32 ≤ factor a x - 1 ∧ factor a x - 1 ≤ 2*x^2 := by
  obtain ⟨hy,sy,eq⟩ := root ha sa px sx
  let y := Real.sqrt (1-(a*x)^2)
  have py : 0 < y := by unfold y; linarith
  have m : x^2/16 ≤ (a*x)^2 := by
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right (show 1/16 ≤ a^2 by nlinarith) (sq_nonneg x)]
  have n : (a*x)^2 ≤ x^2 := by
    rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have low : x^2/32 ≤ 1-y := by unfold y; nlinarith [sq_nonneg (1-y)]
  have up : 1-y ≤ x^2 := by unfold y; nlinarith
  change _ ≤ 1/y-1 ∧ 1/y-1 ≤ _
  rw [le_sub_iff_add_le,le_div_iff₀ py,sub_le_iff_le_add,div_le_iff₀ py]
  change 1/2 ≤ y at hy
  change y ≤ 1 at sy
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left sy (sq_nonneg x),
    mul_le_mul_of_nonneg_left hy (sq_nonneg x)]

theorem smooth {a x y : ℝ} (ha : 1/4 ≤ a) (sa : a ≤ 1)
    (px : 0 ≤ x) (sx : x ≤ 1/2) (py : 0 ≤ y) (sy : y ≤ 1/2) :
    |factor a x-factor a y| ≤ 4*|x^2-y^2| := by
  let s := Real.sqrt (1-(a*x)^2)
  let t := Real.sqrt (1-(a*y)^2)
  obtain ⟨hs,_,es⟩ := root ha sa px sx
  obtain ⟨ht,_,et⟩ := root ha sa py sy
  change 1/2 ≤ s at hs
  change 1/2 ≤ t at ht
  have ps : 0 < s := by linarith
  have pt : 0 < t := by linarith
  have e : (factor a x-factor a y)*(s*t*(t+s)) = a^2*(x^2-y^2) := by
    change (1/s-1/t)*_ = _
    rw [show (1/s-1/t)*(s*t*(t+s))=t^2-s^2 by field_simp; ring]
    unfold t s
    rw [es,et]; ring
  have z : 1/4 ≤ s*t*(t+s) := by nlinarith [show 1/4 ≤ s*t by nlinarith]
  have h := congrArg abs e
  rw [abs_mul,abs_of_pos (by positivity : 0 < s*t*(t+s)),
    abs_mul,abs_of_nonneg (sq_nonneg a)] at h
  linarith only [h, mul_le_mul_of_nonneg_left z (abs_nonneg (factor a x-factor a y)),
    mul_le_of_le_one_left (abs_nonneg (x^2-y^2)) (show a^2 ≤ 1 by nlinarith)]

noncomputable def wave (a : ℕ → ℝ) (i : ℕ) (x : ℝ) :=
  ∑ j ∈ range i, 2*arcsin (a j*x)
noncomputable def slope (a : ℕ → ℝ) (i : ℕ) (x : ℝ) :=
  ∑ j ∈ range i, 2*a j*factor (a j) x

lemma zero (a : ℕ → ℝ) (i : ℕ) : slope a i 0 = ∑ j ∈ range i, 2*a j := by
  simp [slope, factor]

lemma derivative {a : ℕ → ℝ} {i : ℕ} {x : ℝ}
    (ha : ∀ j < i, 1/4 ≤ a j ∧ a j ≤ 1) (hx : 0 ≤ x) (sx : x ≤ 1/2) :
    HasDerivAt (wave a i) (slope a i x) x := by
  unfold wave slope
  apply HasDerivAt.fun_sum
  intro j hj
  obtain ⟨p,s⟩ := ha j (mem_range.mp hj)
  have d := (Real.hasDerivAt_arcsin
    (show a j*x ≠ -1 by nlinarith) (show a j*x ≠ 1 by nlinarith)).comp x
    ((hasDerivAt_id' x).const_mul (a j))
  convert d.const_mul 2 using 1 <;> try rfl
  unfold factor
  ring

end CradleSlope
open CradleSlope

theorem cradle_arcsine_slope_control {n : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < n, 1/4 ≤ a j ∧ a j ≤ 1) :
    let P := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*Real.arcsin (a j*x)
    let D := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*a j*(1/Real.sqrt (1-(a j*x)^2))
    ∀ i ≤ n, (i:ℝ)/2 ≤ D i 0 ∧ D i 0 ≤ 2*i ∧
      ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 →
        HasDerivAt (P i) (D i x) x ∧ D i 0*(x^2/32) ≤ D i x-D i 0 ∧
        D i x-D i 0 ≤ D i 0*(2*x^2) ∧
        ∀ y : ℝ, 0 ≤ y → y ≤ 1/2 → |D i x-D i y| ≤ D i 0*(4*|x^2-y^2|) := by
  intro P D i hi
  have h (j) (hj : j ∈ range i) := ha j ((mem_range.mp hj).trans_le hi)
  change (i:ℝ)/2 ≤ slope a i 0 ∧ slope a i 0 ≤ 2*i ∧ _
  rw [zero]
  refine ⟨?_,?_,?_⟩
  · simpa [div_eq_mul_inv] using
      (sum_le_sum (s:=range i) (f:=fun _ => (1:ℝ)/2) (g:=fun j => 2*a j)
        (fun j hj => by linarith [(h j hj).1]))
  · simpa [mul_comm] using
      (sum_le_sum (s:=range i) (f:=fun j => 2*a j) (g:=fun _ => (2:ℝ))
        (fun j hj => by linarith [(h j hj).2]))
  intro x px sx
  refine ⟨CradleSlope.derivative (fun j hj => ha j (hj.trans_le hi)) px sx,?_⟩
  change slope a i 0 * _ ≤ slope a i x - slope a i 0 ∧
    slope a i x - slope a i 0 ≤ slope a i 0 * _ ∧
    ∀ y : ℝ, 0 ≤ y → y ≤ 1/2 → |slope a i x-slope a i y| ≤ slope a i 0*_
  rw [zero]
  unfold CradleSlope.slope
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  refine ⟨sum_le_sum fun j hj => ?_, sum_le_sum fun j hj => ?_, ?_⟩
  · obtain ⟨u,v⟩ := h j hj
    linarith only [mul_le_mul_of_nonneg_left (excess u v px sx).1 (by linarith : 0 ≤ 2*a j)]
  · obtain ⟨u,v⟩ := h j hj
    linarith only [mul_le_mul_of_nonneg_left (excess u v px sx).2 (by linarith : 0 ≤ 2*a j)]
  intro y py sy
  rw [← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  obtain ⟨u,v⟩ := h j hj
  have pos : 0 ≤ 2*a j := by linarith
  rw [← mul_sub, abs_mul,abs_of_nonneg pos]
  exact mul_le_mul_of_nonneg_left (smooth u v px sx py sy) pos
