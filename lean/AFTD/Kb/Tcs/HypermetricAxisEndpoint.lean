import AFTD.Prelude

/-!
# hypermetric_axis_endpoint

Topic: combinatorics   Node: d1a8d92fe4a2

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Helper for the axial route to hypermetric_stationary_coordinates and the test of the inverse sign condition.

On a finite set with nonnegative real t and real signed masses c of total one assume ∑ⱼ cⱼ(tᵢ−tⱼ)/(tᵢ+tⱼ)=0 for every i, with 0/0 evaluated as zero. For every positive M bounding all tᵢ from above, the total charge at M is nonnegative.
-/

open Finset in
theorem hypermetric_axis_endpoint {I : Type*} [Fintype I]
    (t c : I → ℝ) (ht : ∀ i, 0 ≤ t i) (mass : ∑ i, c i = 1)
    (eq : ∀ i, ∑ j, c j * ((t i - t j) / (t i + t j)) = 0)
    (M : ℝ) (hm : 0 < M) (upper : ∀ i, t i ≤ M) :
    0 ≤ ∑ i, if t i = M then c i else 0 := by
  let K := fun i j => (t i-t j)/(t i+t j)
  have eq' (j) : ∑ i, c i * K i j = 0 := by
    rw [← neg_zero,← eq j,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold K
    rw [add_comm (t i),← neg_sub (t j) (t i),neg_div,mul_neg]
  let g := fun z : ℝ => ∑ i, c i * (if t i = M then 1+z else
    (1-z)*((M+z*t i)/(M-z*t i)))
  have g0 : g 0 = 1 := by
    simp [g,hm.ne',mass]
  have g1 : g 1 = 2 * (∑ i, if t i = M then c i else 0) := by
    unfold g
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by split <;> ring
  have cont : ContinuousOn g (Set.Icc 0 1) := by
    unfold g
    apply continuousOn_finsetSum
    intro i _
    by_cases e : t i = M
    · simp only [if_pos e]; fun_prop
    simp only [if_neg e]
    apply continuousOn_const.mul
    apply ContinuousOn.mul
    · fun_prop
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    intro z hz
    exact (sub_pos.mpr ((mul_le_of_le_one_left (ht i) hz.2).trans_lt
      ((upper i).lt_of_ne e))).ne'
  by_contra! bad
  have h1 : g 1 < 0 := by rw [g1]; linarith
  obtain ⟨z,hz,hg⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) cont
    (show (0:ℝ) ∈ Set.Icc (g 1) (g 0) from ⟨h1.le,by rw [g0];norm_num⟩)
  have zl : z < 1 := hz.2.lt_of_ne (fun h => h1.ne (h ▸ hg))
  have zp := hz.1
  have dn (i) : 0 < M-z*t i := sub_pos.mpr
    ((mul_le_mul_of_nonneg_left (upper i) zp).trans_lt (mul_lt_of_lt_one_left hm zl))
  let a := fun i => (M-z*t i)/(M+z*t i)
  let b := fun i => (M+z*t i)/(M-z*t i)
  have term (i j) : a i * b j = 1 + K i j * a i - K i j * b j := by
    have u : 0 < M+z*t i := by have := ht i; positivity
    by_cases e : t i + t j = 0
    · have h : t i = 0 := by linarith only [e,ht i,ht j]
      have h' : t j = 0 := by linarith only [h,e]
      simp [a,b,K,h,h',hm.ne']
    unfold a b K
    field_simp [u.ne',e,(dn j).ne']
    ring
  have id : (∑ i, c i*a i) * (∑ j, c j*b j) = 1 := by
    calc
      _ = ∑ i, ∑ j, (c i*c j + c i*a i*(c j*K i j) - c j*b j*(c i*K i j)) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by linear_combination c i*c j * (term i j)
      _ = 1 := by
        have zero : (∑ i, ∑ j, c j*b j*(c i*K i j)) = 0 := by
          rw [sum_comm]
          simp_rw [← mul_sum,eq',mul_zero,sum_const_zero]
        have e (i) : ∑ j, c j*K i j = 0 := eq i
        simp only [sum_sub_distrib,sum_add_distrib]
        rw [zero]
        simp_rw [← mul_sum,e,mass,mul_zero,mul_one,sum_const_zero,add_zero,sub_zero]
        exact mass
  have relation : g z = (1-z)*(∑ j, c j*b j) := by
    unfold g
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold b
    split
    next h =>
      have ne := (dn j).ne'
      rw [h] at ne ⊢
      field_simp [ne,(sub_pos.mpr zl).ne']
    next => ring
  rw [hg] at relation
  have zero := (mul_eq_zero.mp relation.symm).resolve_left (sub_pos.mpr zl).ne'
  rw [zero,mul_zero] at id
  exact zero_ne_one id
