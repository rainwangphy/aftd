import AFTD.Prelude
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuDyadicLift
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# lu_tridiagonal_cubic_lift

Topic: graphs   Node: 24c05824deb4

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Cubic substitution of cyclic tridiagonal transfers, experiments 65955, 65957, 65959 and 65962.

In any field where a(1−a)−1 is nonzero for every a, let a finite list of pairs (d,c) have all c nonzero. Suppose the product of the corresponding transfers with rows (X−d,−c),(1,0), multiplied in reverse order, has trace X to the list length and determinant one. There is a list of three times the length with the same properties. The d entries may be nonzero. This supplies the cubic step before imposing the split needed for zero diagonal.
-/

set_option maxHeartbeats 2400000
namespace LUPot
open Polynomial
variable {F : Type} [Field F]
noncomputable section

abbrev Mat (F : Type) := Matrix (Fin 2) (Fin 2) F

def P (x : F[X]) : List (F × F) → Mat (F[X])
  | [] => 1
  | (d,c)::l => P x l * LUJac.M (x-C d) c

def atNeg : List (F × F) → Mat F
  | [] => 1
  | (d,c)::l => atNeg l * !![-1-d,-c;1,0]

def good (l : List (F × F)) := ∀ a ∈ l, a.2 ≠ 0
def q (a : F) : F := a*(1-a)-1
def H (x : F[X]) (a t : F) : Mat (F[X]) := !![x^2-x+1,0;x-C a,C t]
def line (a t : F) : Mat F := !![1-a,t;q a/t,a]

lemma line_step (a t w b : F) (ht : t ≠ 0) (hw : w ≠ 0) (hb : q b ≠ 0) :
    !![-1-(-1+w*(1-a-b)),-(w*t);1,0] * line a t =
      line b (-w*q b) * !![-1-(-1+w*(1-a-b)),-(w*t);1,0] := by
  have eq : q b / (-w*q b) = -(1/w) := by field_simp
  unfold line
  rw [eq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try unfold q) <;> field_simp <;> ring

lemma block_step (x : F[X]) (a t w b : F) :
    LUJac.M (x-C (1-b)) (q b) * (LUJac.M (x-C b) (-w) *
      (LUJac.M (x-C (-1)) w * H x a t)) =
      H x b (-w*q b) * LUJac.M (x^3-C (-1+w*(1-a-b))) (w*t) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [H,LUJac.M, q,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

lemma chain (hq : ∀ a : F, q a ≠ 0)
    {l : List (F × F)} (hl : good l) (a t : F) (ht : t ≠ 0) :
    ∃ (b s : F) (u : List (F × F)), s ≠ 0 ∧ good u ∧ u.length = 3*l.length ∧
      atNeg l * line a t = line b s * atNeg l ∧
      ∀ x : F[X], P x u * H x a t = H x b s * P (x^3) l := by
  induction l generalizing a t with
  | nil => exact ⟨a,t,[],ht,hl,by simp,by simp [atNeg],by simp [P]⟩
  | cons z l ih =>
    obtain ⟨d,c⟩ := z
    have hc : c ≠ 0 := hl (d,c) (by simp)
    have hw : c/t ≠ 0 := div_ne_zero hc ht
    let w := c/t
    let b := 1-a-(d+1)/w
    have he : d = -1+w*(1-a-b) := by
      have hw' : w ≠ 0 := hw
      unfold b
      field_simp
      ring
    have ec : c = w*t := by unfold w; field_simp
    obtain ⟨r,s,u,hs,hu,len,e,g⟩ := ih
      (fun p hp => hl p (List.mem_cons_of_mem _ hp)) b (-w*q b)
      (mul_ne_zero (neg_ne_zero.mpr hw) (hq b))
    refine ⟨r,s,(-1,w)::(b,-w)::(1-b,q b)::u,hs,?_,?_,?_,?_⟩
    · simp only [good,List.forall_mem_cons] at hu ⊢
      exact ⟨hw,neg_ne_zero.mpr hw,hq b,hu⟩
    · simp only [List.length_cons,len]
      omega
    · rw [atNeg, Matrix.mul_assoc]
      conv_lhs => arg 2; rw [he,ec]
      rw [line_step a t w b ht hw (hq b),← Matrix.mul_assoc,e,Matrix.mul_assoc,← he,← ec]
    · intro x
      simp only [P, Matrix.mul_assoc]
      rw [block_step,← Matrix.mul_assoc,g x,Matrix.mul_assoc,← he,← ec]

lemma get_line (hq : ∀ a : F, q a ≠ 0) (B : Mat F)
    (tr : B.trace=1) (det : B.det=1) :
    ∃ a t : F, t ≠ 0 ∧ B = line a t := by
  rw [Matrix.trace_fin_two] at tr
  rw [Matrix.det_fin_two] at det
  have e : B 0 0 = 1 - B 1 1 := by linear_combination tr
  have h : B 0 1 * B 1 0 = q (B 1 1) := by
    rw [e] at det
    unfold q
    linear_combination -det
  have ht : B 0 1 ≠ 0 := fun z => hq _ (by rw [← h,z,zero_mul])
  have eq : B 1 0 = q (B 1 1) / B 0 1 := (eq_div_iff ht).mpr (by rw [mul_comm,h])
  refine ⟨B 1 1,B 0 1,ht,?_⟩
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [line,e,eq]

lemma line_close (B : Mat F) (det : B.det=1) {a b t s : F}
    (h : B * line a t = line b s * B) (hc : B * line a t = line a t * B) :
    b=a ∧ s=t := by
  have e := congrArg (fun M => M * B.adjugate) (h.symm.trans hc)
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate,det,one_smul,Matrix.mul_one] at e
  exact ⟨congrArg (fun M => M 1 1) e,congrArg (fun M => M 0 1) e⟩

lemma eval_atNeg (l : List (F × F)) :
    (evalRingHom (-1)).mapMatrix (P X l) = atNeg l := by
  induction l with
  | nil => simp [P,atNeg]
  | cons z l ih =>
    obtain ⟨d,c⟩ := z
    rw [P, map_mul, ih, atNeg]
    congr 1
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [LUJac.M]

lemma cube_x (l : List (F × F)) :
    (compRingHom (X^3)).mapMatrix (P X l) = P (X^3) l := by
  induction l with
  | nil => simp [P]
  | cons z l ih =>
    obtain ⟨d,c⟩ := z
    rw [P,map_mul,ih,P]
    congr 1
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [LUJac.M]

lemma det_nonzero {t : F} (ht : t ≠ 0) (a : F) :
    (H X a t).det ≠ 0 := by
  have hn : (X^2 - X + 1 : F[X]) ≠ 0 := by
    intro eq
    have k := congrArg (fun x : F[X] => x.coeff 2) eq
    simp [coeff_add,coeff_sub,coeff_X_pow,coeff_X,coeff_one] at k
  simp [Matrix.det_fin_two,H, mul_ne_zero hn (C_ne_zero.mpr ht)]

lemma map_tr {R : Type} [CommRing R] (f : F[X] →+* R) (A : Mat (F[X])) :
    f A.trace = (f.mapMatrix A).trace := by
  simp [Matrix.trace_fin_two]

end
end LUPot

namespace LUPot
variable {F : Type} [Field F]

inductive Split : F → F → List (F × F) → List F → Prop
  | nil (r : F) : Split r r [] []
  | step {r s b y : F} {l : List (F × F)} {u : List F}
      (hy : y ≠ 0) (hs : s ≠ 0) (tail : Split s b l u) :
      Split r b ((y+s,r*y)::l) (y::s::u)

end LUPot

open Polynomial LUPot in
theorem lu_tridiagonal_cubic_lift {F : Type} [Field F]
    (hq : ∀ a : F, LUPot.q a ≠ 0)
    (l : List (F × F)) (hl : good l)
    (ht : (P X l).trace = X^l.length) (hd : (P X l).det = 1) :
    ∃ u : List (F × F), good u ∧ u.length = 3*l.length ∧
      (P X u).trace = X^u.length ∧ (P X u).det = 1 := by
  let e : F := (-1)^l.length
  have he : e^2 = 1 := by
    unfold e
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    simp
  have htr : (atNeg l).trace = e := by
    rw [← eval_atNeg, ← map_tr, ht]
    simp [e]
  have hdet : (atNeg l).det = 1 := by
    rw [← eval_atNeg, ← RingHom.map_det, hd, map_one]
  have tr : (e • atNeg l).trace = 1 := by
    rw [Matrix.trace_smul,htr,smul_eq_mul,← sq,he]
  have det : (e • atNeg l).det = 1 := by
    rw [Matrix.det_smul,hdet,Fintype.card_fin,he,mul_one]
  obtain ⟨a,t,ht0,eq⟩ := get_line hq _ tr det
  obtain ⟨b,s,u,_,hu,len,move,Hid⟩ := chain hq hl a t ht0
  have com : atNeg l * line a t = line a t * atNeg l := by
    rw [← eq, Matrix.mul_smul,Matrix.smul_mul]
  obtain ⟨eb,es⟩ := line_close _ hdet move com
  subst b s
  have h := Hid X
  have hn := det_nonzero ht0 a
  refine ⟨u,hu,len,?_,?_⟩
  · rw [LUJac.trace_similar _ _ _ h hn,← cube_x,← map_tr,ht,len,pow_mul]
    simp
  · apply mul_right_cancel₀ hn
    rw [one_mul,← Matrix.det_mul,h,Matrix.det_mul,← cube_x,← RingHom.map_det,hd,map_one,mul_one]
