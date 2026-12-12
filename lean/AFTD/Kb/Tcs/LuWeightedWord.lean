import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_weighted_word

Topic: graphs   Node: cc12f45a65fd

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Suppose an even nonempty list l of nonzero field elements has pure trace, meaning that the product of the steps [[x,−c],[1,0]] in reverse list order has trace x raised to the length of l for every nonconstant polynomial x. There is a list of the same length of nonzero increments whose transfer diagonal entries agree modulo X raised to that length.
-/

namespace LUJac
open Polynomial
variable {F : Type} [Field F]
noncomputable section

def M (x : F[X]) (c : F) : Matrix (Fin 2) (Fin 2) F[X] := !![x,-C c;1,0]
def P (x : F[X]) : List F → Matrix (Fin 2) (Fin 2) F[X]
  | [] => 1
  | c :: l => P x l * M x c

def Valid (l : List F) : Prop :=
  (∀ c ∈ l, c ≠ 0) ∧ ∀ x : F[X], 0 < x.natDegree → (P x l).trace = x^l.length

theorem rotate {c : F} {l : List F} (h : Valid (c :: l)) : Valid (l ++ [c]) := by
  have he (x : F[X]) (w : List F) : P x (w ++ [c]) = M x c * P x w := by
    induction w with
    | nil => simp [P]
    | cons a w ih => rw [List.cons_append,P,P,ih,Matrix.mul_assoc]
  constructor
  · intro a ha
    apply h.1
    simpa [or_comm] using ha
  · intro x hx
    rw [he,Matrix.trace_mul_comm,← P,List.length_append,List.length_singleton]
    exact h.2 x hx

theorem base {a : F} (ha : a ≠ 0) : Valid [a,-a] := by
  refine ⟨by simp [ha],?_⟩
  intro x _
  simp [P,M,Matrix.trace_fin_two]
  ring

def diag (b : F) : Matrix (Fin 2) (Fin 2) F[X] := !![C b,0;0,1]

theorem norm_aux (l : List F) (hz : ∀ x ∈ l, x ≠ 0) (b : F) (hb : b ≠ 0) :
    ∃ (w : List F) (a : F) (r : F[X]), w.length = l.length ∧ (∀ x ∈ w, x ≠ 0) ∧
      lu_transfer w * diag b = r • (diag a * P X l) := by
  induction l generalizing b with
  | nil => exact ⟨[],b,1,rfl,by simp,by simp [lu_transfer,P]⟩
  | cons c l ih =>
    let u := -(b*c)⁻¹
    have hc : c ≠ 0 := hz c (by simp)
    have hu : u ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hb hc))
    obtain ⟨w,a,r,hl,hw,he⟩ := ih (fun x h => hz x (List.mem_cons_of_mem _ h)) u hu
    refine ⟨u::w,a,C b*r,by simp [hl],List.forall_mem_cons.mpr ⟨hu,hw⟩,?_⟩
    have hh : !![C u*X, (1 : F[X]);1,0] * diag b =
        C b • (diag u * M X c) := by
      have heq : b*u*c = -1 := by unfold u; field_simp
      have e := congrArg (C : F →+* F[X]) heq
      simp only [map_mul,map_neg,map_one] at e
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [M,diag] <;> first | ring1 | linear_combination e
    rw [lu_transfer,Matrix.mul_assoc,hh,Matrix.mul_smul,← Matrix.mul_assoc,he,
      Matrix.smul_mul,smul_smul,Matrix.mul_assoc,P]

theorem zero_diag (w : List F) (hw : Even w.length) :
    (lu_transfer w 0 0).eval 0 = 1 ∧ (lu_transfer w 1 1).eval 0 = 1 := by
  match w with
  | [] => simp [lu_transfer]
  | [_] => simp at hw
  | a::b::w =>
    have he : Even w.length := by
      simp only [List.length_cons,Nat.even_iff] at hw ⊢; omega
    obtain ⟨h,h'⟩ := zero_diag w he
    simp [lu_transfer,Matrix.mul_apply,Fin.sum_univ_two,h,h']

end
end LUJac

open Polynomial in
theorem lu_weighted_word {F : Type} [Field F] (l : List F) (h : LUJac.Valid l)
    (hn : 0 < l.length) (he : Even l.length) :
    ∃ w : List F, w.length = l.length ∧ (∀ x ∈ w, x ≠ 0) ∧
      X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1 := by
  obtain ⟨w,a,r,hl,hz,hh⟩ := LUJac.norm_aux l h.1 1 one_ne_zero
  refine ⟨w,hl,hz,?_⟩
  have h1 : LUJac.diag (1:F) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LUJac.diag]
  rw [h1,Matrix.mul_one] at hh
  have e : lu_transfer w 0 0 + C a * lu_transfer w 1 1 = C a * r * X^l.length := by
    rw [hh,← h.2 X (by simp)]
    simp [LUJac.diag, Matrix.trace_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    ring
  obtain ⟨h0,h1'⟩ := LUJac.zero_diag w (hl.symm ▸ he)
  have eq := congrArg (Polynomial.eval (0:F)) e
  simp [h0,h1',zero_pow hn.ne'] at eq
  have ha : a = -1 := by linear_combination eq
  rw [ha,map_neg,map_one,neg_one_mul,← sub_eq_add_neg] at e
  rw [hl,e]
  exact dvd_mul_left _ _
