import AFTD.Prelude

/-!
# hypermetric_three_block_cnd

Topic: combinatorics   Node: 3cf73fdea76d

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Helper for the axial route to hypermetric_stationary_coordinates and the test of the inverse sign condition.

On a finite set split into three classes of sizes 3,4,3, the hollow symmetric matrix with within-class off-diagonal entries 5/4, 5/16, 15/16 and between-class entries 5/4,5/4,5/8 in order 01,02,12 is strictly negative on nonzero zero-sum vectors.
-/

open Finset in
theorem hypermetric_three_block_cnd {I : Type*} [Fintype I] [DecidableEq I]
    (r : I → Fin 3)
    (count : ∀ f : Fin 3 → ℝ, ∑ i, f (r i) = 3*f 0 + 4*f 1 + 3*f 2) :
    let W : Fin 3 → Fin 3 → ℝ := ![![5/4,5/4,5/4],![5/4,5/16,5/8],![5/4,5/8,15/16]]
    let A := fun i k => if i=k then 0 else W (r i) (r k)
    ∀ v : I → ℝ, v ≠ 0 → (∑ i, v i) = 0 → (∑ i, ∑ k, v i * v k * A i k) < 0 := by
  intro W A v nv hv
  let b : Fin 3 → ℝ := ![0,1,0]
  let c : Fin 3 → ℝ := ![0,0,1]
  let d : Fin 3 → ℝ := ![4,1,3]
  let y := ∑ i, v i * b (r i)
  let z := ∑ i, v i * c (r i)
  have ctot : ∑ i, c (r i) = 3 := by rw [count]; change 3*(0:ℝ)+4*0+3*1 = 3; norm_num
  have dc (i : Fin 3) : d i * c i = 3*c i := by fin_cases i <;> norm_num [d,c]
  have dc2 (i : Fin 3) : d i * (c i)^2 = 3*c i := by fin_cases i <;> norm_num [d,c]
  have dd (i : Fin 3) : W i i = 5/16 * d i := by fin_cases i <;> norm_num [W,d]
  have ww (i k : Fin 3) : W i k = 5/16 * (4-2*(b i+c i)*(b k+c k)-b i*b k+c i*c k) := by
    fin_cases i <;> fin_cases k <;> norm_num [W,b,c]
  have act (i) : (∑ k, v k * A i k) =
      (5/16) * (-2*(b (r i)+c (r i))*(y+z)-b (r i)*y+c (r i)*z-v i*d (r i)) := by
    calc
      _ = (∑ k, v k * W (r i) (r k)) - v i * W (r i) (r i) := by
        have ee : (∑ k, if i=k then v k * W (r i) (r k) else 0) = v i * W (r i) (r i) := by simp
        rw [← ee,← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        by_cases h : i=k <;> simp [A,h]
      _ = _ := by
        have val : (∑ k, v k * W (r i) (r k)) =
            5/16*(4*(∑ k, v k)-2*(b (r i)+c (r i))*(y+z)-b (r i)*y+c (r i)*z) := by
          unfold y z
          simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
          exact sum_congr rfl fun k _ => by rw [ww]; ring
        rw [val,hv,dd]; ring
  let f := fun i => d (r i) * (v i - c (r i)*z/3)^2
  have fp : 0 < ∑ i, f i := by
    have dn (i : Fin 3) : 0 < d i := by fin_cases i <;> norm_num [d]
    have h : ∃ i, v i ≠ c (r i)*z/3 := by
      by_contra! e
      have tot : (∑ i, v i) = z := by
        simp_rw [e]
        rw [← sum_div,← sum_mul,ctot]; ring
      apply nv
      funext i
      rw [e i,← tot,hv]; simp
    obtain ⟨i,hi⟩ := h
    exact sum_pos' (fun k _ => mul_nonneg (dn _).le (sq_nonneg _))
      ⟨i,mem_univ _,mul_pos (dn _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩
  have fe : (∑ i, f i) = (∑ i, v i^2*d (r i)) - z^2 := by
    calc
      _ = (∑ i, v i^2*d (r i)) - 2*z*(∑ i, v i*c (r i)) +
          z^2/3 * (∑ i, c (r i)) := by
        rw [mul_sum _ _ (2*z),mul_sum _ _ (z^2/3),← sum_sub_distrib,← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        unfold f
        linear_combination -2/3*v i*z*(dc (r i)) + z^2/9*(dc2 (r i))
      _ = _ := by rw [ctot]; change _ - 2*z*z + _ = _; ring
  have eq : (∑ i, ∑ k, v i * v k * A i k) =
      5/16 * (-2*(y+z)^2-y^2+z^2-∑ i, v i^2*d (r i)) := by
    calc
      _ = ∑ i, v i * (∑ k, v k * A i k) := by
        simp only [mul_sum,mul_assoc]
      _ = 5/16 * (-2*(y+z)*((∑ i, v i*b (r i))+(∑ i, v i*c (r i))) -
          y*(∑ i, v i*b (r i)) + z*(∑ i, v i*c (r i)) - ∑ i, v i^2*d (r i)) := by
        simp_rw [act]
        simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      _ = _ := by change 5/16 * (-2*(y+z)*(y+z)-y*y+z*z-_) = _; ring
  linarith only [eq,fe,fp,sq_nonneg (y+z),sq_nonneg y]
