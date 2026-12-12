import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferCycleBound
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraphEgirthLowerBound
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.M

/-!
# lu_signed_trace_girth

Topic: graphs   Node: b4d84a1ebe94

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let w be a word of n nonzero elements of a field F. If the diagonal entries of its polynomial transfer agree modulo X^n then Λ over F has girth 2n whenever k ≥ 2 and k+4 or k+5 equals 2n.
-/

namespace LUWalk
open Polynomial
variable {F : Type} [Field F]

def twist (R : Type) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![1,0;0,-1]

theorem twist_sq (R : Type) [CommRing R] : twist R * twist R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twist, Matrix.mul_apply, Fin.sum_univ_two]

theorem neg_transfer (w : List F) :
    lu_transfer (w.map Neg.neg) = (-1 : F[X]) ^ w.length •
      (twist F[X] * lu_transfer w * twist F[X]) := by
  induction w with
  | nil => simp [lu_transfer,twist_sq]
  | cons a w ih =>
    have he : !![C (-a)*X, (1 : F[X]); 1,0] =
        - (twist F[X] * !![C a * X, 1; 1,0] * twist F[X]) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [twist]
    rw [List.map_cons, lu_transfer, ih, he, List.length_cons, pow_succ, lu_transfer, mul_smul,
      Matrix.smul_mul, neg_one_smul, Matrix.mul_neg]
    simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ (twist F[X]) (twist F[X]),twist_sq,
      Matrix.mul_one]

theorem cayley {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

theorem signed_square (w : List F) :
    let M := lu_transfer w * twist F[X]
    lu_transfer (w.map Neg.neg ++ w) - 1 = (-1 : F[X]) ^ w.length • (M.trace • M) := by
  dsimp only
  rw [lu_transfer_append, neg_transfer, Matrix.mul_smul]
  have hd : (lu_transfer w * twist F[X]).det = -((-1 : F[X]) ^ w.length) := by
    rw [Matrix.det_mul, lu_transfer_det]
    simp [twist, Matrix.det_fin_two]
  have hsq : (-1 : F[X]) ^ w.length * (-1) ^ w.length = 1 := by
    rw [← mul_pow]; simp
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (lu_transfer w * _), cayley,hd,
    neg_smul,sub_neg_eq_add,smul_add,smul_smul,smul_smul,hsq,one_smul,add_sub_cancel_right]

end LUWalk

open Polynomial in
theorem lu_signed_trace_girth (F : Type) [Field F]
    (w : List F) (hz : ∀ a ∈ w, a ≠ 0)
    (ht : X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k+4 = 2*w.length ∨ k+5 = 2*w.length) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*w.length := by
  let v := w.map Neg.neg ++ w
  have hv : ∀ a ∈ v, a ≠ 0 := by
    intro a ha
    rcases List.mem_append.mp ha with hm|hm
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
      exact neg_ne_zero.mpr (hz b hb)
    · exact hz a hm
  have hlen : v.length = 2*w.length := by simp [v,two_mul]
  have hm : ∀ i j, X ^ w.length ∣ (lu_transfer v - 1) i j := by
    intro i j
    unfold v
    rw [LUWalk.signed_square w,Matrix.smul_apply,Matrix.smul_apply]
    apply dvd_mul_of_dvd_right
    apply dvd_mul_of_dvd_left
    simpa [Matrix.trace_fin_two,LUWalk.twist,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg] using ht
  have hu := lu_transfer_cycle_bound F k w.length hk (by omega) v
    (by intro e; rw [e,List.length_nil] at hlen; omega) hv hm
  have hlow := lazebnik_ustimenko_lambda_graph_egirth_lower_bound F k hk
  have ee : (if Even k then k+4 else k+5) = 2*w.length := by
    simp only [Nat.even_iff]
    split <;> omega
  rw [hlen] at hu
  rw [ee] at hlow
  simp [SimpleGraph.girth, le_antisymm hu hlow]
