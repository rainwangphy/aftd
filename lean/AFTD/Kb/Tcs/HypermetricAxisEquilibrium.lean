import AFTD.Prelude

/-!
# hypermetric_axis_equilibrium

Topic: combinatorics   Node: 78b4d6d7e17b

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Helper for the axial route to hypermetric_stationary_coordinates and the test of the inverse sign condition.

Let finite real arrays a,t,L satisfy ∑ᵢ Lᵢⱼ=1, ∑ᵢ aᵢLᵢⱼ=tⱼ and ∑ₗ Lᵢₗ (1+δⱼₗ)/(1−tⱼtₗ)=1/(1−aᵢtⱼ). Suppose ∑ₗ Lₖₗ/(1−aᵢtₗ)=1/(1−aᵢaₖ) whenever aᵢ≠aₖ. Then for every x on either list a,t the sums of (x−y)/(1−xy) over the two lists y agree, with division by zero giving zero.
-/

open Finset in
theorem hypermetric_axis_equilibrium {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (a : I → ℝ) (t : J → ℝ) (L : I → J → ℝ)
    (mass : ∀ j, ∑ i, L i j = 1)
    (cent : ∀ j, ∑ i, a i * L i j = t j)
    (dual : ∀ i j, ∑ l, L i l * ((if j=l then 2 else 1)/(1-t j*t l)) = 1/(1-a i*t j))
    (pos : ∀ i k, a i ≠ a k → ∑ l, L k l / (1-a i*t l) = 1/(1-a i*a k)) :
    ∀ x, ((∃ i, x = a i) ∨ (∃ j, x = t j)) →
      (∑ k, (x-a k)/(1-x*a k)) = ∑ l, (x-t l)/(1-x*t l) := by
  have get (x : ℝ) (j) : ∑ i, (x-a i)*L i j = x-t j := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,mass,cent,mul_one]
  intro x hx
  rcases hx with ⟨i,rfl⟩|⟨j,rfl⟩
  · calc
      _ = ∑ k, ∑ l, (a i-a k)*L k l/(1-a i*t l) := by
        refine sum_congr rfl fun k _ => ?_
        by_cases h : a i = a k
        · simp [h]
        simp_rw [mul_div_assoc,← mul_sum,pos i k h,mul_one_div]
      _ = _ := by
        rw [sum_comm]
        simp_rw [← sum_div,get]
  · let c := fun l => ((if j=l then 2 else 1):ℝ)/(1-t j*t l)
    calc
      _ = ∑ k, ∑ l, (t j-a k)*L k l*c l := by
        refine sum_congr rfl fun k _ => ?_
        simp only [c,mul_assoc,← mul_sum,dual,mul_one_div,mul_comm (a k) (t j)]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [← sum_mul,get]
        by_cases e : j=l
        · subst l; simp
        · simp [c,e,div_eq_mul_inv]
