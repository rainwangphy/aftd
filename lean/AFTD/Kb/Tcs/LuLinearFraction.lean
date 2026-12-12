import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuTransferFixedBound

/-!
# lu_linear_fraction

Topic: graphs   Node: c9ce141d650a

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

For polynomials A,B over a field, LUFrac.Straight n A B means that the Euclidean algorithm has n successive quotients that are nonzero multiples of X and ends with a nonzero constant and zero. This holds exactly when (A,B) is a common nonzero scalar times the first column of the transfer of n nonzero increments.
-/

namespace LUFrac
open Polynomial
variable {F : Type} [Field F]

def Straight : ℕ → F[X] → F[X] → Prop
  | 0, A, B => B = 0 ∧ ∃ z : F, z ≠ 0 ∧ A = C z
  | n+1, A, B => B ≠ 0 ∧ (∃ a : F, a ≠ 0 ∧ A / B = C a * X) ∧ Straight n B (A % B)

theorem step (w : List F) (z a : F) :
    C z * lu_transfer (w ++ [a]) 0 0 =
        C z * lu_transfer w 0 0 * (C a * X) + C z * lu_transfer w 1 0 ∧
    C z * lu_transfer (w ++ [a]) 1 0 = C z * lu_transfer w 0 0 := by
  simp [lu_transfer_append,lu_transfer,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem size (w : List F) (hw : ∀ a ∈ w, a ≠ 0) (z : F) (hz : z ≠ 0) :
    (C z * lu_transfer w 0 0).degree = w.length ∧
    (C z * lu_transfer w 1 0).degree < w.length := by
  rw [degree_C_mul hz,degree_C_mul hz]
  obtain ⟨ht,hu,_,hv,_⟩ := LUWalk.top w
  refine ⟨degree_eq_of_le_of_coeff_ne_zero ?_ (ht ▸ ?_), (degree_lt_iff_coeff_zero _ _).mpr hv⟩
  · rw [degree_le_iff_coeff_zero]
    intro i hi
    exact hu _ (by exact_mod_cast hi)
  · exact List.prod_ne_zero (fun h => hw 0 h rfl)

theorem size_second (w : List F) (hw : ∀ a ∈ w, a ≠ 0) (h : w ≠ [])
    (z : F) (hz : z ≠ 0) : (C z * lu_transfer w 1 0).degree = ↑(w.length - 1) := by
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w a _ =>
    rw [(step ..).2,List.length_append,List.length_singleton,Nat.add_sub_cancel]
    exact (size w (fun x hx => hw x (List.mem_append_left _ hx)) z hz).1

theorem straight_word (w : List F) (hw : ∀ a ∈ w, a ≠ 0) (z : F) (hz : z ≠ 0) :
    Straight w.length (C z * lu_transfer w 0 0) (C z * lu_transfer w 1 0) := by
  induction w using List.reverseRecOn with
  | nil => simp [Straight,lu_transfer,hz]
  | append_singleton w a ih =>
    have hw' : ∀ x ∈ w, x ≠ 0 := fun x hx => hw x (List.mem_append_left _ hx)
    have ha := hw a (by simp)
    let B := C z * lu_transfer w 0 0
    let R := C z * lu_transfer w 1 0
    let A := C z * lu_transfer (w ++ [a]) 0 0
    obtain ⟨hb,hr⟩ := size w hw' z hz
    have hb' : B ≠ 0 := by
      intro e
      change B.degree = _ at hb
      simp [e] at hb
    have he : A = B*(C a*X)+R := (step w z a).1
    have hm : A % B = R := by
      have hd : B ∣ A-R := by rw [he,add_sub_cancel_right];exact dvd_mul_right _ _
      rw [mod_eq_of_dvd_sub hd,(mod_eq_self_iff hb').mpr (hb.symm ▸ hr)]
    have hd : A / B = C a * X := by
      apply mul_left_cancel₀ hb'
      have hv := EuclideanDomain.div_add_mod A B
      rw [hm] at hv
      linear_combination hv + he
    rw [List.length_append,List.length_singleton,Straight,(step ..).2]
    exact ⟨hb',⟨a,ha,hd⟩,hm.symm ▸ ih hw'⟩

end LUFrac

open Polynomial in
theorem lu_linear_fraction {F : Type} [Field F] (n : ℕ) (A B : F[X]) :
    LUFrac.Straight n A B ↔ ∃ (w : List F) (z : F), w.length = n ∧ (∀ a ∈ w, a ≠ 0) ∧
      z ≠ 0 ∧ C z * lu_transfer w 0 0 = A ∧ C z * lu_transfer w 1 0 = B := by
  constructor
  · induction n generalizing A B with
    | zero =>
      rintro ⟨rfl,z,hz,rfl⟩
      exact ⟨[],z,rfl,by simp,hz,by simp [lu_transfer],by simp [lu_transfer]⟩
    | succ n ih =>
      rintro ⟨_,⟨a,ha,hd⟩,hm⟩
      obtain ⟨w,z,hl,hw,hz,he,hf⟩ := ih B (A%B) hm
      refine ⟨w++[a],z,by simp [hl],?_,hz,?_,?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with h|h
        · exact hw x h
        · exact (List.mem_singleton.mp h).symm ▸ ha
      · rw [(LUFrac.step ..).1,he,hf,← hd,EuclideanDomain.div_add_mod]
      · rw [(LUFrac.step ..).2,he]
  · rintro ⟨w,z,rfl,hw,hz,rfl,rfl⟩
    exact LUFrac.straight_word w hw z hz
