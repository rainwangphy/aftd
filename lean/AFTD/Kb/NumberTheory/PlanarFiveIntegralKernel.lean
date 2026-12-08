import AFTD.Prelude

/-!
# planar_five_integral_kernel

Topic: elementary_number_theory   Node: 84ca337c89c0

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1. Symmetric lattice-strip selection uses the classical integer Helly parity argument.

The submodule of integral relations among five specified vectors of the integer plane, described by the two coordinate equations.
-/

set_option maxHeartbeats 1200000

def planar_five_integral_kernel (P : Fin 5 → ℤ × ℤ) : Submodule ℤ (Fin 5 → ℤ) where
  carrier := {y | (∑ i,y i*(P i).1)=0 ∧ (∑ i,y i*(P i).2)=0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    exact ⟨by simpa [Pi.add_apply,add_mul,Finset.sum_add_distrib,hu.1,hv.1],
           by simpa [Pi.add_apply,add_mul,Finset.sum_add_distrib,hu.2,hv.2]⟩
  smul_mem' := by
    intro s v hv
    exact ⟨by simp [Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum,hv.1],
           by simp [Pi.smul_apply,smul_eq_mul,mul_assoc,←Finset.mul_sum,hv.2]⟩
