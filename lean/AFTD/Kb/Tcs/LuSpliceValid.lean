import AFTD.Prelude
import AFTD.Kb.Tcs.LuMatrixOrbit
import AFTD.Kb.Tcs.LuOrbitTrace
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.M

/-!
# lu_splice_valid

Topic: graphs   Node: 73544db9aa27

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Let F be a field of characteristic different from two and let a,w,a be a palindromic list of nonzero weights with pure trace (LUJac.Valid). For n positive, z a primitive nth root of unity, b nonzero with b^n ≠ 1, put y_i = b z^i. Concatenate n blocks consisting of 2a/(1−y_i), −2a y_i/(1−y_i), followed by w, in increasing order of i from 0 through n−1. The resulting list has length (length(w)+2)n and has pure trace.
-/

namespace LUSplice
open Polynomial LUJac
variable {F E : Type} [Field F] [Field E] {w : List F}
noncomputable section

lemma app (x : F[X]) (u v : List F) : P x (u++v) = P x v * P x u := by
  induction u with
  | nil => simp [P]
  | cons a u ih => rw [List.cons_append,P,ih,P,Matrix.mul_assoc]

lemma mirror (h : w.Palindrome) (x : F[X]) :
    P x w 0 0 = x * P x w 1 0 + P x w 1 1 := by
  induction h with
  | nil => simp [P]
  | singleton a => simp [P,LUJac.M]
  | cons_concat a h ih =>
    rw [P,app]
    simp [P,LUJac.M,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    linear_combination C a * ih

def block (w : List F) (a b : F) := a :: b :: w

lemma singular (w : List F) (u v : F) (x : F[X]) (h : u=0 ∨ v=0) :
    (P x (block w u v)).det = 0 := by
  simp only [block,P,Matrix.det_mul,LUJac.M,Matrix.det_fin_two]
  rcases h with rfl|rfl <;> simp

lemma common_trace (h : w.Palindrome) (a b c : F) (he : b+c=2*a) (x : F[X]) :
    (P x (block w b c)).trace = (P x (a::(w++[a]))).trace := by
  rw [block,P,P,P,app]
  have ht := congrArg (C : F →+* F[X]) he
  rw [map_add,map_mul,map_ofNat] at ht
  simp [P,LUJac.M,Matrix.trace_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  linear_combination -P x w 0 0 * ht + (C b - C a) * mirror h x

def run (f : E → List F) (z : E) : E → ℕ → List F
  | _,0 => []
  | b,n+1 => f b ++ run f z (b*z) n

omit [Field F] in
lemma snoc (f : E → List F) (z b : E) (n : ℕ) :
    run f z b (n+1) = run f z b n ++ f (b*z^n) := by
  induction n generalizing b with
  | zero => simp [run]
  | succ n ih => rw [run,ih,run,pow_succ',← mul_assoc,List.append_assoc]

omit [Field F] in
lemma rev_aux (f : E → List F) (z b c : E) (n : ℕ)
    (h : ∀ i j : ℕ, i+j+1=n → (f (b*z^i)).reverse ++ w = w ++ f (c*z^j)) :
    (run f z b n).reverse ++ w = w ++ run f z c n := by
  induction n generalizing b c with
  | zero => simp [run]
  | succ n ih =>
    have hh := h n 0 (by omega)
    rw [pow_zero,mul_one] at hh
    rw [snoc,List.reverse_append,List.append_assoc,ih b (c*z) ?_,← List.append_assoc,hh,
      List.append_assoc,run]
    intro i j hij
    rw [mul_assoc,← pow_succ']
    exact h _ _ (by omega)

def left (a b : F) := 2*a/(1-b)
def right (a b : F) := -(b*left a b)
def expandBlock (w : List F) (a b : F) := block w (left a b) (right a b)

lemma reflect (h : w.Palindrome) (a b c : F) (he : b*c=1) :
    (expandBlock w a b).reverse ++ w = w ++ expandBlock w a c := by
  have hl (a b c : F) (h : b*c=1) : left a b = right a c := by
    have hc : c ≠ 0 := right_ne_zero_of_mul_eq_one h
    rw [left,right,left,eq_inv_of_mul_eq_one_left h,show (1:F)-c⁻¹ = -(1-c)/c by field_simp;ring]
    simp only [div_div_eq_mul_div,div_neg]
    field_simp
  simp [expandBlock,block,h.reverse_eq,hl a b c he,← hl a c b (by rw [mul_comm,he])]
end
end LUSplice

namespace LUSplice
open Polynomial LUJac
variable {F : Type} [Field F] {w : List F} {n : ℕ} {a z b : F}
noncomputable section

def A (x : F[X]) (w : List F) (a : F) := P x (block w (2*a) 0)
def B (x : F[X]) (w : List F) (a : F) := P x (block w 0 (2*a))

lemma identity (x : F[X]) (w : List F) (a b : F) (hb : b≠1) :
    A x w a - C b • B x w a = (1-C b) • P x (expandBlock w a b) := by
  have hl : (1-C b)*C (left a b) = 2*C a := by
    rw [← map_one C,← map_sub,← map_mul,left,mul_div_cancel₀ _ (sub_ne_zero.mpr hb.symm),map_mul,map_ofNat]
  have hr : (1-C b)*C (right a b) = -(C b*(2*C a)) := by
    rw [right,map_neg,map_mul,← hl];ring
  unfold A B expandBlock block
  simp only [P,Matrix.mul_assoc,← Matrix.mul_smul,← Matrix.mul_sub]
  congr 1
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [LUJac.M,Matrix.mul_apply,Fin.sum_univ_two,map_ofNat,-mul_eq_zero]
  all_goals first | ring1 | exact Or.inl hl.symm | linear_combination -hl | linear_combination hr

lemma expanded_run (hw : ∀ c ∈ w, c ≠ 0) (ha : 2*a ≠ 0)
    (hz : z^n = 1) (hb : b^n ≠ 1) (h0 : b ≠ 0) (m : ℕ) :
    let v := run (expandBlock w a) z b m
    v.length = (w.length+2)*m ∧ (∀ c ∈ v, c ≠ 0) ∧ LUTorus.L (C z) (C b) m ≠ 0 ∧
    ∀ x : F[X], orbit (A x w a) (B x w a) (C z) (C b) m =
      LUTorus.L (C z) (C b) m • P x v := by
  induction m generalizing b with
  | zero => simp [run,orbit,LUTorus.L,P]
  | succ m ih =>
    have hv : (b*z)^n ≠ 1 := by rw [mul_pow,hz,mul_one];exact hb
    have hn : n ≠ 0 := by intro e;exact hb (by rw [e,pow_zero])
    have hz' : z ≠ 0 := by intro e; rw [e,zero_pow hn] at hz;exact zero_ne_one hz
    have hu : b ≠ 1 := fun e => hb (by rw [e,one_pow])
    have hC : 1-C b ≠ (0:F[X]) := by rw [← map_one C,← map_sub];exact C_ne_zero.mpr (sub_ne_zero.mpr hu.symm)
    obtain ⟨hl,hw',hL,hQ⟩ := ih hv (mul_ne_zero h0 hz')
    dsimp only
    rw [run]
    refine ⟨?_,?_,?_,?_⟩
    · rw [List.length_append,hl,Nat.mul_succ]
      simp only [expandBlock,block,List.length_cons];omega
    · have hl' : left a b ≠ 0 := div_ne_zero ha (sub_ne_zero.mpr hu.symm)
      exact List.forall_mem_append.mpr ⟨List.forall_mem_cons.mpr ⟨hl',
        List.forall_mem_cons.mpr ⟨neg_ne_zero.mpr (mul_ne_zero h0 hl'),hw⟩⟩,hw'⟩
    · rw [LUTorus.L,← map_mul]; exact mul_ne_zero hL hC
    · intro x
      rw [orbit,identity x w a b hu,LUTorus.L,← map_mul,hQ,
        Matrix.smul_mul,Matrix.mul_smul,smul_smul,app]
end
end LUSplice

open LUSplice LUJac Polynomial in
theorem lu_splice_valid {F : Type} [Field F] {w : List F} {a : F} (h2 : (2:F) ≠ 0)
    (hs : w.Palindrome) (hw : Valid (a::(w++[a]))) (n : ℕ) (hn : 0 < n) (z b : F)
    (hz : IsPrimitiveRoot z n) (hb : b^n ≠ 1) (h0 : b ≠ 0) :
    let v := run (expandBlock w a) z b n
    v.length = (w.length+2)*n ∧ Valid v := by
  have hw' : ∀ c ∈ w, c ≠ 0 := fun c hc => hw.1 c (by simp [hc])
  obtain ⟨hl,hv,hL,hQ⟩ := expanded_run hw' (mul_ne_zero h2 (hw.1 a (by simp))) hz.pow_eq_one hb h0 n
  refine ⟨hl,hv,?_⟩
  intro x hx
  have ha : (A x w a).trace = x^(w.length+2) := by
    rw [A,common_trace hs a _ _ (add_zero _) x,hw.2 x hx]
    simp
  have ht : (B x w a).trace = (A x w a).trace := by
    rw [B,common_trace hs a _ _ (zero_add _) x,A,common_trace hs a _ _ (add_zero _) x]
  have he := lu_matrix_orbit _ _ (singular w (2*a) 0 x (.inr rfl))
    (singular w 0 (2*a) x (.inl rfl)) ht _ (C b) n hn (hz.map_of_injective C_injective)
  change (orbit (A x w a) (B x w a) (C z) (C b) n).trace = (A x w a).trace^n * _ at he
  rw [hQ,Matrix.trace_smul,smul_eq_mul,ha,← pow_mul,mul_comm _ (LUTorus.L ..)] at he
  exact hl.symm ▸ mul_left_cancel₀ hL he
