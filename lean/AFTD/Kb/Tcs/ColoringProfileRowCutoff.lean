import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.ColoringProfileRowScale

/-!
# coloring_profile_row_cutoff

Topic: information   Node: ffe87f6f169a

Provenance: helper lemma. Whole-row refinement toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For t ≥ 256 and c ≥ 2 suppose 0 < z, cz < 1 and every integer x from 0 to c−1 satisfies xz ≤ (1−(c−x)z)^t. There are a natural cutoff 2 ≤ k < t and reals g ≥ 1, b > 0, 0 < e ≤ 1 such that b ≤ 1−cz g^(k−2), g(1−(c−1)z g^(k−2)) ≥ 1, g^m < 1+ebm for integers 1 ≤ m ≤ k−2, kcz ≤ 1 and tcz < k(1−ecz)^(t−k).
-/

namespace ColoringRows

lemma pow_upper {m : ℕ} {w : ℝ} (hw : 0 < w) (hn : (m : ℝ)*w ≤ 7/25) :
    (Real.exp (7/4*w))^m ≤ 1+23/10*(m : ℝ)*w := by
  let x : ℝ := m*(7/4*w)
  have h1 : 0 ≤ x := by unfold x; positivity
  have h2 : x ≤ 49/100 := by unfold x; linarith
  have he : Real.exp (49/100) ≤ 41/25 := by num_ineq
  let a : ℝ := x*(100/49)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : 0 ≤ 1-a := by unfold a; linarith
  have h := convexOn_exp.2 (Set.mem_univ (49/100 : ℝ)) (Set.mem_univ (0 : ℝ)) ha ha' (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at h
  rw [show a*(49/100) = x by unfold a; ring] at h
  rw [← Real.exp_nat_mul]
  have h3 : Real.exp x ≤ 1+23/10*(m : ℝ)*w := by
    have hm := mul_le_mul_of_nonneg_left he ha
    unfold a x at *
    linarith only [h,hm,h1]
  exact h3

lemma pow_lower {n t : ℕ} {y : ℝ} (hy : 0 ≤ y) (ht : 256 ≤ t) (hnt : n ≤ t)
    (h : (t : ℝ)*y ≤ 7/16) : 5/8 < (1-y)^n := by
  have ht' : (256 : ℝ) ≤ t := by exact_mod_cast ht
  have hsmall : y ≤ 1/500 := by nlinarith
  have hbound : Real.exp (-(21/20*y)) ≤ 1-y := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr hsmall),
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (21/20*y)) (show 0 ≤ 1-y by linarith),hy]
  have hnum : 5/8 < Real.exp (-(147/320)) := by num_ineq
  refine hnum.trans_le (le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le hbound n))
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hn : (n : ℝ) ≤ t := by exact_mod_cast hnt
  linarith only [h,mul_le_mul_of_nonneg_right hn hy]
end ColoringRows

theorem coloring_profile_row_cutoff
    (t c : ℕ) (ht : 256 ≤ t) (hc : 2 ≤ c)
    (z : ℝ) (hz : 0 < z) (hcz : (c : ℝ)*z < 1)
    (h : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t) :
    ∃ (k : ℕ) (g b e : ℝ), 2 ≤ k ∧ k < t ∧ 1 ≤ g ∧ 0 < e ∧ e ≤ 1 ∧ 0 < b ∧
      b ≤ 1-c*z*g^(k-2) ∧ 1 ≤ g*(1-((c : ℝ)-1)*z*g^(k-2)) ∧
      (∀ m : ℕ, 0 < m → m ≤ k-2 → g^m < 1+e*b*m) ∧
      (k : ℝ)*(c*z) ≤ 1 ∧ (t : ℝ)*(c*z) < k*(1-e*c*z)^(t-k) := by
  let r : ℝ := c*z
  let w := ((c : ℝ)-1)*z
  let a : ℝ := t*r
  have ht' : (256 : ℝ) ≤ t := by exact_mod_cast ht
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hr : 0 < r := by unfold r; positivity
  have hw : 0 < w := mul_pos (by linarith) hz
  have ha : 0 < a := by unfold a; positivity
  have hscale : a*w ≤ 7/40 := coloring_profile_row_scale t c ht hc z hz hcz h
  have hw' : w ≤ r := by unfold r w; linarith
  have hr' : r ≤ 2*w := by unfold r w; nlinarith
  have hw2 : w ≤ 27/1000 := by
    have ht2 : 256*w ≤ a := by unfold a; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right ht2 hw.le]
  have hr2 : r ≤ 3/80 := by
    have ht2 : 256*r ≤ a := by unfold a; nlinarith
    nlinarith only [hscale,mul_le_mul_of_nonneg_right ht2 hr.le,
      mul_le_mul_of_nonneg_left hr' ha.le, sq_nonneg (r-3/80)]
  let k := ⌊8/5*a⌋₊ + 2
  have hk : 2 ≤ k := by unfold k; omega
  have hk1 : 8/5*a < (k : ℝ) := by
    unfold k
    push_cast
    linarith [Nat.lt_floor_add_one (8/5*a)]
  have hk2 : (k : ℝ) ≤ 8/5*a+2 := by
    unfold k
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 8/5*a by positivity)]
  have hkt : k < t := by
    have har : a ≤ (t : ℝ)*(3/80) := mul_le_mul_of_nonneg_left hr2 (by positivity)
    exact_mod_cast (show (k : ℝ) < t by linarith)
  have hsmall (m : ℕ) (hm : m ≤ k-2) : (m : ℝ)*w ≤ 7/25 := by
    have h1 : (m : ℝ)+2 ≤ k := by exact_mod_cast (show m+2 ≤ k by omega)
    linarith only [hscale,mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ 8/5*a by linarith) hw.le]
  let g := Real.exp (7/4*w)
  have hg : 1+7/4*w ≤ g := by unfold g; rw [add_comm]; exact Real.add_one_le_exp _
  have hG : g^(k-2) ≤ 5/3 := by
    have hs := hsmall (k-2) le_rfl
    unfold g
    linarith only [hs,ColoringRows.pow_upper hw hs]
  refine ⟨k,g,15/16,5/2*w,hk,hkt,by linarith,by positivity,by linarith,by norm_num,?_,?_,?_,?_,?_⟩
  · change 15/16 ≤ 1-r*g^(k-2)
    linarith only [hr2,mul_le_mul_of_nonneg_left hG hr.le]
  · change 1 ≤ g*(1-w*g^(k-2))
    have hh : 1-5/3*w ≤ 1-w*g^(k-2) := by linarith only [mul_le_mul_of_nonneg_left hG hw.le]
    refine le_trans ?_ (mul_le_mul hg hh (by linarith) (by linarith))
    nlinarith only [mul_nonneg hw.le (sub_nonneg.mpr hw2),hw]
  · intro m hm hle
    have hpos : 0 < (m : ℝ)*w := by positivity
    unfold g
    linarith only [ColoringRows.pow_upper hw (hsmall m hle),hpos]
  · change (k : ℝ)*r ≤ 1
    linarith only [mul_le_mul_of_nonneg_left hr' ha.le,hscale,
      mul_le_mul_of_nonneg_right hk2 hr.le,hr2]
  · have hh : (t : ℝ)*(5/2*w*c*z) ≤ 7/16 := by unfold a r at hscale; linarith
    have hl := ColoringRows.pow_lower (by positivity) ht (Nat.sub_le t k) hh
    change a < _
    linarith only [hk1,mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg (α := ℝ) k)]
