import AFTD.Prelude
import AFTD.Kb.Tcs.LuPowerReflection

/-!
# lu_adjacent_trace_factor

Topic: graphs   Node: ea9ea05a6ea6

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Reflection of word transfers. Experiments 65069 and 65080.

Doubling the central list, inserting h and rescaling the two outside weights by factors with sum equal to product gives trace equal to the product of the traces on the original and modified words. Use prod and cat to replace the central list by an arbitrary matrix. Use the diagonal matrix D with entries 1,β and the matrix S with rows (α,(1−α)X),(0,1). If U is the transfer of the original, the doubled transfer is M(h) S U² D. Apply Cayley–Hamilton and use tr(M(h) S D)=0. Alternatively expand the four entries over a generic commutative ring.
-/

open Matrix Polynomial LUEnds

def lu_adjacent_trace_factor_S {R : Type} [CommRing R] (x α : R) : Matrix (Fin 2) (Fin 2) R :=
  !![α, (1 - α) * x; 0, 1]

def lu_adjacent_trace_factor_D {R : Type} [CommRing R] (β : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, β]

theorem lu_adjacent_trace_factor_identity {R : Type} [CommRing R] (x a z h α β : R) (T : Matrix (Fin 2) (Fin 2) R)
    (hab : α + β = α * β) :
    trace (gen x h * (gen x (α * a) * (T * (gen x z * (gen x a * (T * gen x (β * z))))))) =
      trace (gen x a * (T * gen x z)) * trace (gen x h * (gen x (α * a) * (T * gen x (β * z)))) := by
  have hS : lu_adjacent_trace_factor_S x α * gen x a = gen x (α * a) := by
    ext i j; fin_cases i <;> fin_cases j <;> { simp [lu_adjacent_trace_factor_S, gen, mul_apply, Fin.sum_univ_two]; try ring }
  have hD : gen x z * lu_adjacent_trace_factor_D β = gen x (β * z) := by
    ext i j; fin_cases i <;> fin_cases j <;> { simp [lu_adjacent_trace_factor_D, gen, mul_apply, Fin.sum_univ_two]; try ring }
  have hSD : trace (gen x h * lu_adjacent_trace_factor_S x α * lu_adjacent_trace_factor_D β) = 0 := by
    simp only [trace, diag, Fin.sum_univ_two, mul_apply, gen, lu_adjacent_trace_factor_S, lu_adjacent_trace_factor_D,
      Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one,
      empty_val']
    linear_combination x * hab
  set U := gen x a * (T * gen x z)
  have hU2 : U * U = trace U • U - det U • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> { simp [mul_apply, Fin.sum_univ_two, trace, det_fin_two]; try ring }
  have h1 : gen x h * (gen x (α * a) * (T * (gen x z * (gen x a * (T * gen x (β * z)))))) =
      gen x h * lu_adjacent_trace_factor_S x α * (U * U) * lu_adjacent_trace_factor_D β := by
    rw [← hS, ← hD]
    simp only [U, mul_assoc]
  have h2 : gen x h * (gen x (α * a) * (T * gen x (β * z))) =
      gen x h * lu_adjacent_trace_factor_S x α * U * lu_adjacent_trace_factor_D β := by
    rw [← hS, ← hD]
    simp only [U, mul_assoc]
  rw [h1, h2, hU2]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]
  rw [trace_sub, trace_smul, trace_smul, hSD, smul_zero, sub_zero, smul_eq_mul]

open Polynomial LUEnds in
theorem lu_adjacent_trace_factor {F : Type} [Field F] (a z h α β : F) (t : List F)
    (eq : α+β=α*β) :
    (prod X C ([h,α*a]++t++[z,a]++t++[β*z])).trace =
      (prod X C ([a]++t++[z])).trace * (prod X C ([h,α*a]++t++[β*z])).trace := by
  have hC : C α + C β = C α * C β := by rw [← map_add, ← map_mul, eq]
  simp only [cat, prod.eq_2, prod.eq_1, mul_assoc, map_mul, mul_one]
  exact lu_adjacent_trace_factor_identity X (C a) (C z) (C h) (C α) (C β) (prod X C t) hC
