import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricReverseKernel

/-!
# hypermetric_reverse_contraction

Topic: combinatorics   Node: 2b63f81cfbea

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4, helper for the sign of stationary coordinates by reversing the transfer between the two index sets.

Write x=Lᵀa with x positive, F=LC and u a vector with Cu=1/x entrywise. Assume aₖ²(Fu)ₖ=aₖ and aₖ²(L(1/x))ₖ=aₖ. If xⱼ² Cⱼₗ ≤ ∑ₖ aₖ² Lₖⱼ Fₖₗ across the cut u>0, then for the positive part y of u the squared norms of diag(a)Fy and diag(x)Cy are equal.
-/

open Finset in
theorem hypermetric_reverse_contraction {I J : Type*} [Fintype I] [Fintype J]
    (C : J → J → ℝ) (L F : I → J → ℝ) (a : I → ℝ) (x u : J → ℝ)
    (hx : ∀ j, 0 < x j)
    (mix : ∀ j, ∑ k, a k * L k j = x j)
    (f : ∀ k l, ∑ j, L k j * C j l = F k l)
    (cu : ∀ j, x j * (∑ l, C j l * u l) = 1)
    (au : ∀ k, a k ^ 2 * (∑ l, F k l * u l) = a k)
    (ax : ∀ k, a k ^ 2 * (∑ j, L k j * (x j)⁻¹) = a k)
    (cross : ∀ j l, ¬ (0 < u j ↔ 0 < u l) →
      x j ^ 2 * C j l ≤ ∑ k, a k ^ 2 * L k j * F k l) :
    let y := fun j => max (u j) 0
    (∑ k, (a k * (∑ l, F k l * y l))^2) = ∑ j, (x j * (∑ l, C j l * y l))^2 := by
  intro y
  let T := fun j l => x j ^ 2 * C j l - ∑ k, a k ^ 2 * L k j * F k l
  have act (v : J → ℝ) (j) :
      (∑ l, T j l * v l) = x j ^ 2 * (∑ l, C j l * v l) -
        ∑ k, (a k ^ 2 * (∑ l, F k l * v l)) * L k j := by
    unfold T
    simp only [sub_mul,sum_sub_distrib,sum_mul]
    congr 1
    · simp only [mul_sum,mul_assoc]
    rw [sum_comm]
    simp only [mul_sum,sum_mul]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring
  have row (j) : ∑ l, T j l * u l = 0 := by
    rw [act,sq,mul_assoc,cu,mul_one]
    simp only [au,mix,sub_self]
  have col (l) : ∑ j, (x j)⁻¹ * T j l = 0 := by
    unfold T
    simp only [mul_sub,sum_sub_distrib,mul_sum]
    apply sub_eq_zero.mpr
    have q (j) : (x j)⁻¹ * (x j ^ 2 * C j l) = (∑ k, a k * L k j) * C j l := by
      rw [mix]
      field_simp [(hx j).ne']
    simp_rw [q,sum_mul]
    rw [sum_comm,sum_comm (s := univ (α:=J)) (t:=univ (α:=I))]
    refine sum_congr rfl fun k _ => ?_
    calc
      _ = a k * (∑ j, L k j * C j l) := by simp only [mul_sum,mul_assoc]
      _ = (a k ^ 2 * (∑ j, L k j * (x j)⁻¹)) * F k l := by rw [ax,f]
      _ = _ := by
        simp only [mul_sum,sum_mul]
        refine sum_congr rfl fun j _ => ?_
        ring
  have eq (j) := hypermetric_reverse_kernel T (fun j => (x j)⁻¹) u
    (fun j => inv_pos.mpr (hx j)) col row (fun j l h => sub_nonpos.mpr (cross j l h)) j
  let z := fun j => ∑ l, C j l * y l
  let v := fun k => ∑ l, F k l * y l
  have e (j) : x j ^ 2 * z j = ∑ k, (a k ^ 2 * v k) * L k j :=
    sub_eq_zero.mp ((act y j).symm.trans (eq j))
  have zf (k) : ∑ j, L k j * z j = v k := by
    simp only [z,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,f,v]
  change (∑ k, (a k * v k)^2) = ∑ j, (x j * z j)^2
  calc
    _ = ∑ k, (a k ^ 2 * v k) * (∑ j, L k j * z j) := by
      refine sum_congr rfl fun k _ => ?_
      rw [zf]; ring
    _ = ∑ j, (∑ k, (a k ^ 2 * v k) * L k j) * z j := by
      simp only [mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      rw [← e]; ring
