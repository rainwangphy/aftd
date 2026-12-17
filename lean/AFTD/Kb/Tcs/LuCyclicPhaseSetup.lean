import AFTD.Prelude
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_cyclic_phase_setup

Topic: graphs   Node: 5a61bbe6b467

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Fourier cancellation for the coefficients of the trace of a cyclic transfer. Experiment 65011.

Over a finite field of order q the set words F L consists of all length L lists of nonzero elements and has size (q−1)^L. Put edge(a) equal to the matrix with rows (1+Xa,Xa) and (−Xa,−Xa). Every nonempty product has trace with constant coefficient 1. It generates the weighted independent-set coefficients of a cycle. The constant term assertion allows evaluating a multiplicative character of truncated units on its trace.
-/

namespace LUPhase
open Polynomial Matrix Finset
noncomputable section
variable {F : Type} [Field F]
abbrev Mat (F : Type) [Field F] := Matrix (Fin 2) (Fin 2) F[X]

def edge (a : F) : Mat F := !![1+X*C a, X*C a; -(X*C a), -(X*C a)]

def block : List F → Mat F
  | [] => 1
  | a::w => edge a * block w

def cycle (w : List F) := (block w).trace

def unit (P : F[X]) : Prop := eval 0 P=1

def primitive (d : ℕ) (χ : F[X] → ℂ) : Prop :=
  (∀ P, unit P → ‖χ P‖=1) ∧
  (∀ P Q, unit P → unit Q → χ (P*Q)=χ P*χ Q) ∧
  (∀ P Q, unit P → unit Q → X^(d+1) ∣ P-Q → χ P=χ Q) ∧
  ∃ c : F, χ (1+X^d*C c) ≠ 1

open scoped Classical in
def alphabet (F : Type) [Field F] [Fintype F] : Finset F := univ.erase 0

open scoped Classical in
def words (F : Type) [Field F] [Fintype F] : ℕ → Finset (List F)
  | 0 => {[]}
  | n+1 => (alphabet F ×ˢ words F n).image fun (a,v) => a::v

end
end LUPhase
set_option maxHeartbeats 1400000
namespace LUPhase
open Polynomial Matrix Finset
variable {F : Type} [Field F] {d : ℕ} {w : List F}

lemma join (a b : List F) : block (a++b) = block a * block b := by
  induction a with
  | nil => simp [block]
  | cons x a ih => simp only [List.cons_append,block,ih,mul_assoc]

lemma e00 (a : F) : edge a 0 0=1+X*C a := rfl
lemma e01 (a : F) : edge a 0 1=X*C a := rfl
lemma e10 (a : F) : edge a 1 0= -(X*C a) := rfl
lemma e11 (a : F) : edge a 1 1= -(X*C a) := rfl

lemma determinant (w : List F) : (block w).det = X^w.length * C ((w.map fun x => -x).prod) := by
  induction w with
  | nil => simp [block]
  | cons a w ih =>
    rw [block,det_mul,ih,List.length_cons,List.map_cons,List.prod_cons,pow_succ,
      map_mul,map_neg,det_fin_two]
    simp only [e00,e01,e10,e11]
    ring

lemma base (w : List F) :
    eval 0 (block w 0 0)=1 ∧ eval 0 (block w 0 1)=0 ∧ eval 0 (block w 1 0)=0 ∧
    eval 0 (block w 1 1)=(if w.isEmpty then 1 else 0) := by
  classical
  induction w with
  | nil => simp [block]
  | cons a w ih =>
    simp [block,edge,Matrix.mul_apply,Fin.sum_univ_two,ih.1,ih.2.1]

lemma const (w : List F) (ne : w≠[]) : unit (cycle w) := by
  unfold unit cycle
  rw [trace_fin_two,eval_add,(base w).1,(base w).2.2.2]
  cases w <;> simp_all

lemma cons_inj : Function.Injective (fun q : F × List F => q.1::q.2) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ h
  simpa using h

section
variable [Fintype F]
open Classical
lemma letters (F : Type) [Field F] [Fintype F] : (alphabet F).card=Nat.card F-1 := by
  rw [alphabet,card_erase_of_mem (mem_univ _),card_univ,Nat.card_eq_fintype_card]

lemma size (F : Type) [Field F] [Fintype F] (d : ℕ) :
    (words F d).card=(Nat.card F-1)^d := by
  induction d with
  | zero => simp [words]
  | succ d ih => rw [words,card_image_of_injective _ cons_inj,card_product,letters,ih,pow_succ']

lemma mem {d : ℕ} {w : List F} :
    w ∈ words F d ↔ w.length=d ∧ ∀ x ∈ w, x ≠ 0 := by
  induction d generalizing w with
  | zero => cases w <;> simp [words]
  | succ d ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp [words,alphabet,ih]
      tauto

lemma sum_first {G : Type} [AddCommMonoid G] (d : ℕ) (f : List F → G) :
    ∑ w ∈ words F (d+1), f w =
      ∑ a ∈ alphabet F, ∑ v ∈ words F d, f (a::v) := by
  rw [words,sum_image cons_inj.injOn,sum_product]

lemma sum_last {G : Type} [AddCommMonoid G] (d : ℕ) (f : List F → G) :
    ∑ w ∈ words F (d+1), f w =
      ∑ v ∈ words F d, ∑ b ∈ alphabet F, f (v++[b]) := by
  induction d generalizing f with
  | zero => simp [sum_first,show words F 0={[]} from rfl]
  | succ d ih =>
    rw [sum_first,sum_first (F:=F) d]
    apply sum_congr rfl
    intro a _
    simpa only [List.cons_append] using ih (fun v => f (a::v))
end
end LUPhase

open LUPhase Finset Polynomial in
theorem lu_cyclic_phase_setup {F : Type} [Field F] [Fintype F] (L : ℕ) :
    (words F L).card=(Nat.card F-1)^L ∧
    (∀ w : List F, w ∈ words F L ↔ w.length=L ∧ ∀ x ∈ w, x ≠ 0) ∧
    ∀ w : List F, w≠[] → unit (cycle w) := ⟨size F L, fun _ => mem, const⟩
