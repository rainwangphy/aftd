import AFTD.Prelude

/-!
# hypermetric_axis_critical_variance

Topic: combinatorics   Node: 8de76969628a

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

At distinct strictly positive tᵢ on a finite type with real masses cᵢ summing to one, suppose ∑ⱼ cⱼ(tᵢ−tⱼ)/(tᵢ+tⱼ)=0 for all i. At every a with cₐ<0 the signed sum ∑ⱼ cⱼ((tₐ−tⱼ)/(tₐ+tⱼ))² exceeds one.
-/

open Finset in
theorem hypermetric_axis_critical_variance {I : Type*} [Fintype I]
    (t c : I → ℝ) (ht : ∀ i, 0 < t i) (inj : Function.Injective t)
    (mass : ∑ i, c i = 1)
    (eq : ∀ i, ∑ j, c j * ((t i - t j) / (t i + t j)) = 0)
    (a : I) (neg : c a < 0) :
    1 < ∑ j, c j * ((t a - t j) / (t a + t j))^2 := by
  classical
  let K := fun i j => 2 * t i / (t i + t j)
  have k (i) : ∑ j, K i j * c j = 1 := by
    calc
      _ = ∑ j, (c j * ((t i - t j)/(t i+t j)) + c j) := by
        refine sum_congr rfl fun j _ => ?_
        have := add_pos (ht i) (ht j)
        unfold K
        field_simp
        ring
      _ = 1 := by rw [sum_add_distrib,eq,mass,zero_add]
  have off (i l) (hil : i ≠ l) : ∑ j, K i j * c j * K j l = 0 := by
    calc
      _ = ∑ j, (2*t i / (t i - t l)) * (K i j * c j - K l j * c j) := by
        refine sum_congr rfl fun j _ => ?_
        have p := add_pos (ht i) (ht j)
        have q := add_pos (ht l) (ht j)
        have d := sub_ne_zero.mpr (inj.ne hil)
        unfold K
        rw [add_comm (t j) (t l)]
        field_simp
        ring
      _ = 0 := by rw [← mul_sum,sum_sub_distrib,k,k,sub_self,mul_zero]
  have norm : (∑ j, K a j * c j * K j a) * c a = 1 := by
    calc
      _ = ∑ l, (∑ j, K a j * c j * K j l) * c l := by
        symm
        exact sum_eq_single_of_mem a (mem_univ a) fun l _ h => by rw [off a l (Ne.symm h),zero_mul]
      _ = ∑ j, K a j * c j * (∑ l, K j l * c l) := by
        simp only [sum_mul]
        rw [sum_comm]
        simp only [mul_sum,mul_assoc]
      _ = 1 := by simp_rw [k,mul_one]; exact k a
  have bad : (∑ j, K a j * c j * K j a) < 0 := by
    by_contra! h
    linarith only [norm,mul_nonpos_of_nonneg_of_nonpos h neg.le]
  have id : (∑ j, c j * ((t a - t j)/(t a + t j))^2) +
      (∑ j, K a j * c j * K j a) = 1 := by
    rw [← sum_add_distrib, ← mass]
    refine sum_congr rfl fun j _ => ?_
    have p := add_pos (ht a) (ht j)
    unfold K
    rw [add_comm (t j) (t a)]
    field_simp
    ring
  linarith
