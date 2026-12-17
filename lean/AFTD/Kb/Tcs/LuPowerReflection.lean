import AFTD.Prelude
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuTraceProductPrimePowers
import AFTD.Kb.Tcs.LuMonicHeadLabels
import AFTD.Kb.Tcs.M

/-!
# lu_power_reflection

Topic: graphs   Node: 6903ea376315

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Matching coefficients and weighted Jacobi transfers. Experiments 65052.

Let F have odd characteristic p, d=p^j. In the quotient by X^d write W for the word-order product of matrices with rows (X,−a),(1,0), and J for the matrix with rows (1,−X),(0,−1). A word s of 4d nonzero letters realizes −J. If W(u)=W(v) and tr(J W(t))=0 in the quotient, then the polynomial trace on u, s, reversed v and t is divisible by X^d.
-/

set_option maxHeartbeats 5200000
set_option maxRecDepth 5500
namespace LUEnds
open Polynomial Matrix
noncomputable section
abbrev Two (R : Type) := Matrix (Fin 2) (Fin 2) R
variable {R F : Type} [CommRing R] [Field F]
def gen (x a : R) : Two R := !![x,-a;1,0]
def rev (x : R) : Two R := !![1,-x;0,-1]
def prod (x : R) (c : F →+* R) : List F → Two R
  | [] => 1
  | a::w => gen x (c a) * prod x c w
lemma cat (x : R) (c : F →+* R) (u v : List F) :
    prod x c (u++v)=prod x c u * prod x c v := by
  induction u with
  | nil => simp [prod]
  | cons a u ih => rw [List.cons_append,prod,prod,ih,mul_assoc]

lemma copies (x : R) (c : F →+* R) (k : ℕ) :
    prod x c (List.replicate k 1)=gen x 1 ^ k := by
  induction k with
  | zero => simp [prod]
  | succ k ih => rw [List.replicate_succ,prod,ih,map_one,pow_succ']

lemma swap (x a : R) : gen x a * rev x * gen x a = a • rev x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gen,rev,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] <;> ring

lemma pal (x : R) (c : F →+* R) (w : List F) :
    prod x c w * rev x * prod x c w.reverse = c w.prod • rev x := by
  induction w with
  | nil => simp [prod]
  | cons a w ih =>
    rw [List.reverse_cons,cat,prod,prod,prod,mul_one,List.prod_cons,map_mul,
      mul_assoc (gen x (c a)),←mul_assoc _ (prod x c w.reverse),
      mul_assoc (gen x (c a)),ih,Matrix.mul_smul,Matrix.smul_mul,swap,smul_smul,
      mul_comm (c w.prod)]

lemma nilpower (p j : ℕ) [Fact p.Prime] [CharP R p] (x : R)
    (nil : x^(p^j)=0) : gen x 1 ^ (2*p^j) = -1 := by
  let A := gen x (1:R)
  have tr : (A^(p^j)).trace=0 := by rw [LUWalk.frob_trace p];simpa [A,gen,trace_fin_two] using nil
  have dt : (A^(p^j)).det=1 := by rw [det_pow];simp [A,gen,det_fin_two]
  have ch (B : Two R) : B^2=B.trace • B-B.det • (1 : Two R) := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [pow_two,trace_fin_two,det_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.smul_apply,smul_eq_mul] <;> ring
  change A ^ (2*p^j) = _
  rw [Nat.mul_comm, pow_mul,ch,tr,dt,zero_smul,one_smul,zero_sub]

def invG (x : R) : Two R := !![0,1;-1,x]
lemma undo (x : R) : gen x 1*invG x=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gen,invG,Matrix.mul_apply,Fin.sum_univ_two]

lemma build (x t : R) (e : 2*t=1) :
    -invG x * gen x 2 * gen x (-1) * (-(invG x*invG x)) * gen x t = -rev x := by
  have h1 : -invG x * gen x 2=!![-1,0;0,-2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gen,invG,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have h2 : gen x (-1)*invG x=!![-1,2*x;0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gen,invG,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have h3 : invG x * gen x t=!![1,0;0,t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gen,invG,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [h1,mul_neg,neg_mul,mul_assoc _ (gen x (-1)),←mul_assoc (gen x (-1)),h2,
    mul_assoc _ _ (gen x t),mul_assoc,h3]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rev,Matrix.mul_apply,Fin.sum_univ_two] <;> first | linear_combination x*e | linear_combination -x*e | linear_combination e | ring

def splice (F : Type) [Field F] (d : ℕ) : List F :=
  List.replicate (2*d-1) 1 ++ [2,-1] ++ List.replicate (2*d-2) 1 ++ [(2:F)⁻¹]

lemma splice_ok (h2 : (2:F) ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    (splice F d).length=4*d ∧ ∀ a ∈ splice F d, a≠0 := by
  constructor
  · simp [splice];omega
  intro a ha
  intro h; subst a
  simp [splice,Ne.symm h2] at ha

lemma splice_eq (p j : ℕ) [Fact p.Prime] [CharP R p] (x : R) (c : F →+* R)
    (h2 : (2:F)≠0) (nil : x^(p^j)=0) : prod x c (splice F (p^j))= -rev x := by
  let d := p^j
  have hd : 1 ≤ d := pow_pos (Fact.out : Nat.Prime p).pos _
  have core : gen x 1 ^ (2*d) = -1 := nilpower p j x nil
  have a : gen x 1 ^ (2*d-1)= -invG x := by
    calc
      _ = gen x 1 ^ (2*d-1) * (gen x 1 * invG x) := by rw [undo,mul_one]
      _ = _ := by rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel (by omega : 1≤2*d),core,
        neg_mul,one_mul]
  have b : gen x 1 ^ (2*d-2)= -(invG x * invG x) := by
    calc
      _ = gen x 1 ^ (2*d-2) * (gen x 1 * invG x) := by rw [undo,mul_one]
      _ = _ := by rw [←mul_assoc,←pow_succ,show 2*d-2+1=2*d-1 by omega,a,neg_mul]
  have t : 2*c (2:F)⁻¹=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg c (mul_inv_cancel₀ h2)
  change prod x c (splice F d)=_
  rw [splice,cat,cat,cat,copies,copies,a,b,prod,prod,prod,mul_one,prod,prod,mul_one,
    map_ofNat,map_neg,map_one,←mul_assoc]
  exact build x _ t

lemma transfer_eq (w : List F) : LUJac.P X w.reverse=prod X C w := by
  have h (u : List F) (a : F) : LUJac.P X (u++[a])=LUJac.M X a * LUJac.P X u := by
    induction u with
    | nil => simp [LUJac.P]
    | cons b u ih => rw [List.cons_append,LUJac.P,ih,LUJac.P,mul_assoc]
  induction w with
  | nil => simp [LUJac.P,prod]
  | cons a w ih => rw [List.reverse_cons,h,ih,prod]; rfl

lemma maps (f : F[X] →+* R) (w : List F) :
    (prod X C w).map f=prod (f X) (f.comp C) w := by
  have e (a : F) : (gen X (C a)).map f=gen (f X) ((f.comp C) a) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gen]
  induction w with
  | nil => simp [prod]
  | cons a w ih => rw [prod,Matrix.map_mul,e,ih,prod]

end
end LUEnds
namespace LUEnds
open Polynomial Matrix
noncomputable section
abbrev Res (F : Type) [Field F] (d : ℕ) := AdjoinRoot ((X:F[X])^d)
def point (F : Type) [Field F] (d : ℕ) : Res F d := AdjoinRoot.mk _ X
def embed (F : Type) [Field F] (d : ℕ) : F →+* Res F d := (AdjoinRoot.mk _).comp C
def word {F : Type} [Field F] (d : ℕ) (w : List F) :=
  prod (point F d) (embed F d) w
end
end LUEnds

open LUEnds Polynomial in
theorem lu_power_reflection {F : Type} [Field F] (h2 : (2:F) ≠ 0)
    (p j : ℕ) [Fact p.Prime] [CharP F p] :
    let d := p^j
    ∃ s : List F, s.length=4*d ∧ (∀ a ∈ s, a≠0) ∧
      word d s= -rev (point F d) ∧
      ∀ u v t : List F, word d u=word d v →
        (rev (point F d)*word d t).trace=0 →
        X^d ∣ (LUJac.P X (u++s++v.reverse++t).reverse).trace := by
  intro d
  have hd : 1 ≤ d := pow_pos (Fact.out : Nat.Prime p).pos _
  letI : Nontrivial (Res F d) := AdjoinRoot.nontrivial _ (by
    rw [degree_X_pow];exact_mod_cast (by omega : d≠0))
  letI : CharP (Res F d) p := charP_of_injective_ringHom (embed F d).injective p
  have nx : point F d^d=0 := by
    unfold point
    rw [←map_pow,AdjoinRoot.mk_eq_zero]
  have e : word d (splice F d) = -rev (point F d) :=
    splice_eq p j _ _ h2 nx
  refine ⟨_,(splice_ok h2 hd).1,(splice_ok h2 hd).2,e,?_⟩
  intro u v t eq ht
  rw [transfer_eq,←AdjoinRoot.mk_eq_zero,AddMonoidHom.map_trace,maps]
  change (word d (u++splice F d++v.reverse++t)).trace=0
  unfold word at *
  rw [cat,cat,cat,eq,e,mul_neg,neg_mul,neg_mul,pal,Matrix.smul_mul,
    Matrix.trace_neg,Matrix.trace_smul,ht,smul_zero,neg_zero]
