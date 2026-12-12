import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuTransferDet

/-!
# lu_transfer_fixed_bound

Topic: graphs   Node: b8710ae6e478

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

For a nonempty word w of nonzero field elements and a two by two polynomial matrix M with determinant nonzero at zero, suppose that each row i of lu_transfer w times M minus M is divisible by X to the power d i. Then d 0 + d 1 is at most the length of w.
-/

namespace LUWalk
open Polynomial
variable {F : Type} [Field F]

theorem top (w : List F) :
    (lu_transfer w 0 0).coeff w.length = w.prod ∧
    (∀ j, w.length < j → (lu_transfer w 0 0).coeff j = 0) ∧
    (∀ j, w.length ≤ j → (lu_transfer w 0 1).coeff j = 0) ∧
    (∀ j, w.length ≤ j → (lu_transfer w 1 0).coeff j = 0) ∧
    (∀ j, w.length < j → (lu_transfer w 1 1).coeff j = 0) := by
  induction w with
  | nil =>
    simp [lu_transfer, coeff_one]
    omega
  | cons a w ih =>
    obtain ⟨ht, h00, h01, h10, h11⟩ := ih
    simp only [lu_transfer, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      List.length_cons, List.prod_cons, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [ht,h01 _ (by omega)]; ring
    · rintro (_|j) hj
      · omega
      · simp [coeff_mul_X,coeff_mul_C,h00 _ (by omega : w.length < j), h01 _ (by omega : w.length ≤ j+1)]
    · exact fun j hj => h00 j (by omega)
    · rintro (_|j) hj
      · omega
      · simp [coeff_mul_X,coeff_mul_C,h10 _ (by omega : w.length ≤ j), h11 _ (by omega : w.length < j+1)]
    · exact fun j hj => h10 j (by omega)

end LUWalk

open Polynomial in
theorem lu_transfer_fixed_bound {F : Type} [Field F] (w : List F) (hw : w ≠ [])
    (h : ∀ a ∈ w, a ≠ 0) (M : Matrix (Fin 2) (Fin 2) F[X]) (hM : M.det.coeff 0 ≠ 0)
    (d : Fin 2 → ℕ)
    (hf : ∀ i j, X ^ d i ∣ (lu_transfer w * M - M) i j) :
    d 0 + d 1 ≤ w.length := by
  have hd : X ^ (d 0 + d 1) ∣ (lu_transfer w * M - M).det := by
    rw [pow_add, Matrix.det_fin_two]
    refine dvd_sub (mul_dvd_mul (hf 0 0) (hf 1 1)) ?_
    exact mul_dvd_mul (hf 0 1) (hf 1 0)
  have eq : lu_transfer w * M - M = (lu_transfer w - 1) * M := by rw [sub_mul, one_mul]
  rw [eq, Matrix.det_mul] at hd
  have hc := (prime_X (R := F)).pow_dvd_of_dvd_mul_right _ (mt X_dvd_iff.mp hM) hd
  by_contra! hl
  have hz := X_pow_dvd_iff.mp hc _ hl
  have heq : (lu_transfer w - 1).det =
      (lu_transfer w).det + 1 - lu_transfer w 0 0 - lu_transfer w 1 1 := by
    simp [Matrix.det_fin_two]
    ring
  have hp : w.length ≠ 0 := by simpa using hw
  obtain ⟨ht, _, _, _, _⟩ := LUWalk.top w
  have hs : (lu_transfer w 1 1).coeff w.length = 0 := by
    cases w with
    | nil => contradiction
    | cons a w =>
      simp [lu_transfer, Matrix.mul_apply, Fin.sum_univ_two,
        (LUWalk.top w).2.2.2.1 (w.length+1) (by omega)]
  have e : (-1 : F[X]) ^ w.length = C ((-1 : F) ^ w.length) := by simp
  rw [heq, lu_transfer_det, e] at hz
  simp only [coeff_sub, coeff_add, ht,hs,coeff_one,coeff_C,if_neg hp] at hz
  simp at hz
  exact h 0 hz rfl
