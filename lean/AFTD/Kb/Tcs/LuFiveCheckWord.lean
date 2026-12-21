import AFTD.Prelude
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.M

/-!
# lu_five_check_word

Topic: graphs   Node: 5468583f59ac

Provenance: helper lemma. Certificate checker for lu_five_ternary_runs, OP-3475, arXiv:2612.15984, Conjecture 1.

In any field of characteristic five, negate the casts of a list of natural numbers passing LUPureCert.test. The resulting Jacobi word has nonzero weights and pure trace.
-/

namespace LUPureCert
open Polynomial LUJac
variable {F : Type} [Field F]

def plus : List ℕ → List ℕ → List ℕ
  | [],b => b
  | a,[] => a
  | a::u,b::v => (a+b)::plus u v

def times (c : ℕ) (u : List ℕ) := u.map (c*·)

def rows : List ℕ → List ℕ × List ℕ × List ℕ × List ℕ
  | [] => ([1],[],[],[1])
  | u::l =>
    let (a,b,c,d) := rows l
    (plus (0::a) b,times u a,plus (0::c) d,times u c)

def tr (l : List ℕ) :=
  let (a,_,_,d) := rows l
  plus a d

def pure : ℕ → List ℕ → Bool
  | 0,[a] => a%5 == 1
  | n+1,a::u => (a%5 == 0) && pure n u
  | _,_ => false

def test (l : List ℕ) : Bool :=
  l.all (fun a => a%5 != 0) && pure l.length (tr l)

noncomputable def val (x : F[X]) : List ℕ → F[X]
  | [] => 0
  | a::l => (a: F[X]) + x * val x l

lemma plus_val (x : F[X]) (a b : List ℕ) : val x (plus a b) = val x a + val x b := by
  induction a generalizing b with
  | nil => simp [plus,val]
  | cons a l ih =>
    cases b with
    | nil => simp [plus,val]
    | cons b m => rw [plus,val,ih,val,val,Nat.cast_add]; ring

lemma times_val (x : F[X]) (b : ℕ) (a : List ℕ) : val x (times b a) = b * val x a := by
  unfold times
  induction a with
  | nil => simp [val]
  | cons a l ih => rw [List.map_cons,val,ih,val,Nat.cast_mul]; ring

noncomputable def mat (x : F[X]) (s : List ℕ × List ℕ × List ℕ × List ℕ) :=
  !![val x s.1,val x s.2.1;val x s.2.2.1,val x s.2.2.2]

lemma spec (x : F[X]) (l : List ℕ) :
    P x (l.map (fun n : ℕ => -(n:F))) = mat x (rows l) := by
  induction l with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P,mat,rows,val]
  | cons a l ih =>
    rw [List.map_cons,P,ih,rows]
    cases h : rows l with
    | mk b z =>
      obtain ⟨c,d,e⟩ := z
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [mat,LUJac.M,Matrix.mul_apply,Fin.sum_univ_two,plus_val,times_val,val] <;> ring

variable [CharP F 5]

lemma mod_eq (n : ℕ) : (n : F[X]) = ((n%5:ℕ) : F[X]) := by
  calc
    _ = ((n%5+5*(n/5) : ℕ) : F[X]) := congrArg (Nat.cast : ℕ → F[X]) (Nat.mod_add_div n 5).symm
    _ = _ := by rw [Nat.cast_add, Nat.cast_mul,CharP.cast_eq_zero F[X] 5,zero_mul,add_zero]

lemma pure_val (x : F[X]) (n : ℕ) (l : List ℕ) (h : pure n l = true) :
    val x l = x^n := by
  induction n generalizing l with
  | zero =>
    match l with
    | [] => simp [pure] at h
    | [a] =>
      simp only [pure,beq_iff_eq] at h
      rw [val,mod_eq a,h]
      simp [val]
    | _::_::_ => simp [pure] at h
  | succ n ih =>
    cases l with
    | nil => simp [pure] at h
    | cons a l =>
      simp only [pure,Bool.and_eq_true,beq_iff_eq] at h
      rw [val,mod_eq a,h.1,Nat.cast_zero,zero_add,ih _ h.2,pow_succ']

end LUPureCert

open Polynomial LUPureCert

theorem lu_five_check_word {F : Type} [Field F] [CharP F 5] (l : List ℕ)
    (h : LUPureCert.test l = true) : LUJac.Valid (l.map (fun a : ℕ => -(a:F))) := by
  simp only [LUPureCert.test,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := h
  constructor
  · intro a he
    obtain ⟨b,hm,rfl⟩ := List.mem_map.mp he
    apply neg_ne_zero.mpr
    rw [Ne,CharP.cast_eq_zero_iff F 5,Nat.dvd_iff_mod_eq_zero]
    exact bne_iff_ne.mp (List.all_eq_true.mp ha b hm)
  · intro x _
    rw [spec,List.length_map,Matrix.trace_fin_two]
    have ht := pure_val x l.length (LUPureCert.tr l) hb
    dsimp [tr] at ht
    rw [plus_val] at ht
    exact ht
