import AFTD.Prelude
import AFTD.Kb.Tcs.LuSignedTraceGirth
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuTransfer

/-!
# lu_monomial_inflation

Topic: graphs   Node: fac65147299b

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Compare arXiv:2209.01896 Theorem 2 and (36) for dyadic lifting. Variable multiplier from a monomial path. The calculation for the reversed transfer is also in LUWide.rev_matrix of lu_edge_cycle_matching_halves.

Suppose there is a word u of 2h+1 nonzero increments whose upper left transfer entry is a nonzero constant times X^(2h+1). Put m=2(h+1). Any even word of nonzero increments whose transfer is the identity modulo X^(n+1) yields a word m times as long with transfer the identity modulo X^(mn+1).
-/

namespace LUInflate
open Polynomial
abbrev Mat (F : Type) [Field F] := Matrix (Fin 2) (Fin 2) F[X]

def Path (F : Type) [Field F] (h : ℕ) : Prop :=
  ∃ (u : List F) (z : F), u.length=2*h+1 ∧ (∀ a ∈ u, a≠0) ∧ z≠0 ∧
    C z * lu_transfer u 0 0 = X^(2*h+1)

end LUInflate

set_option maxHeartbeats 2800000
namespace LUInflate
open Polynomial
variable {F : Type} [Field F]
noncomputable section

lemma rev (w : List F) : lu_transfer w.reverse = (lu_transfer w).transpose := by
  induction w with
  | nil => simp [lu_transfer]
  | cons a w ih =>
    rw [List.reverse_cons,lu_transfer_append,ih]
    simp only [lu_transfer,Matrix.one_mul,Matrix.transpose_mul]
    congr 1
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp

def frame (u : List F) : Mat F := !![1,lu_transfer u 1 0; 0,lu_transfer u 0 0]

def sub (u : List F) := compRingHom (X*lu_transfer u 0 0)

def block (u : List F) (r s : F) : List F := u.reverse.map Neg.neg ++ [-r] ++ u ++ [s]

theorem block_eq {u : List F} (ho : Odd u.length) (r s : F) :
    lu_transfer (block u r s) * frame u = frame u * (sub u).mapMatrix (lu_transfer [r,s]) := by
  have det := lu_transfer_det u
  rw [Matrix.det_fin_two,ho.neg_one_pow] at det
  rw [block,lu_transfer_append,lu_transfer_append,lu_transfer_append,
    LUWalk.neg_transfer,List.length_reverse,ho.neg_one_pow,rev]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [frame,sub,lu_transfer,LUWalk.twist,Matrix.one_mul,Matrix.mul_apply,
      Matrix.smul_apply,Matrix.transpose_apply,Fin.sum_univ_two,RingHom.mapMatrix_apply,Matrix.map_apply] <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
    first | ring1 | linear_combination -det | linear_combination -lu_transfer u 1 0 * det |
      linear_combination -lu_transfer u 0 0 * det |
      linear_combination -(lu_transfer u 1 0 + C s * X * lu_transfer u 0 0) * det

end
end LUInflate

set_option maxHeartbeats 2500000
namespace LUInflate
open Polynomial
variable {F : Type} [Field F] {u : List F} {h : ℕ}

lemma expand (len : u.length=2*h+1) (un : ∀ a ∈ u, a≠0)
    (w : List F) (ev : Even w.length) (nz : ∀ a ∈ w, a ≠ 0) :
    ∃ v : List F, v.length = 2*(h+1)*w.length ∧ (∀ a ∈ v, a ≠ 0) ∧
      lu_transfer v * frame u = frame u * (sub u).mapMatrix (lu_transfer w) := by
  match w with
  | [] => exact ⟨[],by simp,by simp,by simp [lu_transfer]⟩
  | [a] => simp at ev
  | a::b::w =>
    simp only [List.forall_mem_cons] at nz
    have he : Even w.length := by simp only [Nat.even_iff,List.length_cons] at ev ⊢; omega
    obtain ⟨v,l,nn,eq⟩ := expand len un w he nz.2.2
    refine ⟨block u a b ++ v,?_,?_,?_⟩
    · simp only [List.length_cons,block,List.length_append,List.length_map,List.length_reverse,
        List.length_nil,len,l];ring
    · simp only [block,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_map,
        List.mem_reverse]
      exact ⟨⟨⟨⟨fun x hx => neg_ne_zero.mpr (un x hx),by simp [nz.1]⟩,un⟩,by simp [nz.2.1]⟩,nn⟩
    change lu_transfer _ * frame u = frame u * (sub u).mapMatrix (lu_transfer ([a,b]++w))
    rw [lu_transfer_append,lu_transfer_append,map_mul,Matrix.mul_assoc,
      block_eq (show Odd u.length from ⟨h,len⟩),← Matrix.mul_assoc,eq,Matrix.mul_assoc]

lemma spread {A : Mat F} {D : F[X]} (h : ∀ i j, D ∣ A i j) (B C : Mat F) :
    ∀ i j, D ∣ (B*A*C) i j := by
  have k : ∀ i j, D ∣ (B*A) i j := by
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right (h ..) _) (dvd_mul_of_dvd_right (h ..) _)
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  exact dvd_add (dvd_mul_of_dvd_left (k ..) _) (dvd_mul_of_dvd_left (k ..) _)

end LUInflate

open Polynomial in
theorem lu_monomial_inflation {F : Type} [Field F] {h : ℕ} (a : LUInflate.Path F h)
    (w : List F) (n : ℕ) (ev : Even w.length) (nz : ∀ a ∈ w, a ≠ 0)
    (d : ∀ i j, X^(n+1) ∣ (lu_transfer w - 1) i j) :
    ∃ v : List F, v.length = 2*(h+1)*w.length ∧ (∀ a ∈ v, a ≠ 0) ∧
      ∀ i j, X^(2*(h+1)*n+1) ∣ (lu_transfer v - 1) i j := by
  obtain ⟨u,z,len,un,hz,hc⟩ := a
  obtain ⟨v,l,nn,eq⟩ := LUInflate.expand len un w ev nz
  refine ⟨v,l,nn,?_⟩
  let J := LUInflate.frame u
  let f := LUInflate.sub u
  let A := f.mapMatrix (lu_transfer w - 1)
  let c := lu_transfer u 0 0
  have d' : ∀ i j, (X*c)^(n+1) ∣ A i j := by
    intro i j
    have e := map_dvd f (d i j)
    rw [map_pow,show f X=X*c by simp [f,c,LUInflate.sub]] at e
    exact e
  have e : J * A = (lu_transfer v - 1) * J := by
    unfold A f J
    rw [map_sub,map_one,Matrix.sub_mul,Matrix.one_mul,eq,Matrix.mul_sub,Matrix.mul_one]
  have det : J.det = c := by simp [J,LUInflate.frame,Matrix.det_fin_two,c]
  have nc : c ≠ 0 := by
    intro he
    exact (pow_ne_zero (2*h+1) (X_ne_zero (R:=F))) (by rw [←hc,show lu_transfer u 0 0=0 from he,mul_zero])
  have t : X^(2*(h+1)) ∣ X*c := by
    have h' : X^(2*h+1) ∣ c := ⟨C z⁻¹,by
      rw [←hc,mul_right_comm,←map_mul,mul_inv_cancel₀ hz,map_one,one_mul]⟩
    rw [show 2*(h+1)=2*h+1+1 by omega,pow_succ']
    exact mul_dvd_mul_left _ h'
  intro i j
  have m := LUInflate.spread d' J J.adjugate i j
  rw [e,Matrix.mul_assoc,Matrix.mul_adjugate,det,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,pow_succ,mul_comm X c,
    mul_left_comm _ c] at m
  apply dvd_trans _ ((mul_dvd_mul_iff_left nc).mp m)
  rw [pow_succ,pow_mul]
  exact mul_dvd_mul_right (pow_dvd_pow_of_dvd (by rwa [mul_comm c X]) n) _
