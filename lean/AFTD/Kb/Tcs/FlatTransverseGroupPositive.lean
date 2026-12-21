import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatTransverseCenteredBound

/-!
# flat_transverse_group_positive

Topic: quantum   Node: 60b53d0530a9

Provenance: helper lemma. Helper for OP-4076, flat_observable_sharp_transverse_response. Reuses the channel identity from qubit_spherical_commutator_energy and the projection calculation of flat_observable_two_sided_energy.

Let A be a family of Hermitian r by r matrices. Let P be its trace projection as defined by QUniform.part and suppose there is a class assigned to each index such that P(AⱼAᵢ)+δᵢⱼ I/r equals AⱼAᵢ within a class and vanishes across classes. For every Hermitian family C the sum over i,j of Re Tr(Cⱼ P(AⱼAᵢ) Cᵢ) is at least −∑‖Cᵢ‖²/r.
-/

open Matrix Finset QUniform FlatAction
open scoped Matrix
namespace FlatLines
noncomputable section
variable {r m : ℕ} {A C : Fam r m}
lemma partition_square {α : Type} [DecidableEq α] (R : Fin m → α)
    (X : Fam r m) :
    0 ≤ ∑ j, ∑ i, if R j = R i then ((X j)ᴴ * X i).trace.re else 0 := by
  have hh : 0 ≤ ∑ a ∈ univ.image R, energy (∑ i, if R i = a then X i else 0) :=
    sum_nonneg fun a _ => ep _
  have e (a) : energy (∑ i, if R i = a then X i else 0) =
      ∑ j, ∑ i, if R j = a then (if R j = R i then ((X j)ᴴ * X i).trace.re else 0) else 0 := by
    simp only [energy,Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum,trace_sum,Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases h : R j = a
    · simp [h,eq_comm (a := a)]
      split <;> simp_all
    · simp [h]
  simp_rw [e] at hh
  rw [sum_comm] at hh
  refine hh.trans_eq (sum_congr rfl (fun j _ => ?_))
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp

end
end FlatLines

open FlatResidual in
theorem flat_transverse_group_positive {r m : ℕ} {A : Fam r m}
    {α : Type} [DecidableEq α] (R : Fin m → α) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ j i, part A (A j * A i) +
        (if j=i then (((1/(r:ℝ)):ℝ):ℂ) • (1:Mat r) else 0) =
        if R j = R i then A j * A i else 0)
    (C : Fam r m) (hc : ∀ i, (C i).IsHermitian) :
    0 ≤ dotR C (block A C) + (1/(r:ℝ))*FlatResidual.cost C := by
  have h := FlatLines.partition_square R (fun i => A i * C i)
  have e (j i) : (if R j = R i then ((A j * C j)ᴴ * (A i * C i)).trace.re else 0) =
      (C j * ((part A (A j * A i) +
         (if j=i then (((1/(r:ℝ)):ℝ):ℂ) • (1:Mat r) else 0))*C i)).trace.re := by
    rw [hg,conjTranspose_mul,(ha j).eq,(hc j).eq]
    split <;> simp [Matrix.mul_assoc]
  simp_rw [e] at h
  simp only [Matrix.add_mul,Matrix.mul_add,ite_mul,Matrix.smul_mul,Matrix.one_mul,
    mul_ite,Matrix.mul_zero,Matrix.mul_smul,trace_add,Complex.add_re,
    sum_add_distrib,apply_ite Matrix.trace,trace_zero,trace_smul,smul_eq_mul,
    apply_ite Complex.re,Complex.zero_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,Finset.sum_ite_eq,mem_univ,if_true] at h
  rw [FlatResidual.cost_eq hc]
  simpa only [block,dotR,Matrix.mul_sum,trace_sum,Complex.re_sum,Finset.mul_sum] using h
