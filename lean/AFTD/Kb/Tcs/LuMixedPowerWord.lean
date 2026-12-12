import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuSignedTraceGirth
import AFTD.Kb.Tcs.LuTraceProductPrimePowers
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.NatSegment

/-!
# lu_mixed_power_word

Topic: graphs   Node: 4ba8bf15f406

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

In odd prime characteristic p, let a,d,d−a+1 and all letters of z be nonzero. For A = U(1), S = A⁻¹ U(a) lu_transfer(z) U(d) diag(1,−1), suppose twice tr(AS) equals tr(A) tr(S) and X^(length(z)+1) divides tr(S). For any natural r,s a word of p^r + (length(z)+1)p^s nonzero letters exists with its transfer diagonal entries congruent modulo X to the power of its length.
-/

namespace LUWalk
open Polynomial
variable {F : Type} [Field F]

theorem repeat_word (w : List F) (m : ℕ) :
    lu_transfer (List.replicate m w).flatten = lu_transfer w ^ m := by
  induction m with
  | zero => simp [lu_transfer]
  | succ m ih => rw [List.replicate_succ,List.flatten_cons,lu_transfer_append,ih,pow_succ]

theorem replicate_info (w : List F) (h : ∀ a ∈ w, a ≠ 0) (m : ℕ) :
    (List.replicate m w).flatten.length = w.length*m ∧
    (∀ a ∈ (List.replicate m w).flatten, a ≠ 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih.1,Nat.mul_succ,add_comm]
    refine ⟨rfl, ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with he|he
    · exact h a he
    · exact ih.2 a he

end LUWalk

namespace LUWalk
open Polynomial
variable {F : Type} [Field F]

noncomputable def U (a : F) : Matrix (Fin 2) (Fin 2) F[X] := !![C a * X, 1;1,0]
noncomputable def A (F : Type) [Field F] : Matrix (Fin 2) (Fin 2) F[X] := !![X,1;1,0]
noncomputable def Ai (F : Type) [Field F] : Matrix (Fin 2) (Fin 2) F[X] := !![0,1;1,-X]
noncomputable def B (a : F) (z : List F) := U a * lu_transfer z
noncomputable def E (d : F) := U d * twist F[X]
noncomputable def S (a d : F) (z : List F) := Ai F * B a z * E d
noncomputable def T (a d : F) (z : List F) := U (d-a+1) * twist F[X] * lu_transfer z

theorem identities (a d : F) (z : List F) :
    A F * S a d z = B a z * E d ∧
    E d * S a d z = T a d z * E d := by
  have ha : A F * Ai F = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [A,Ai,Matrix.mul_apply,Fin.sum_univ_two]
  have he : E d * Ai F * U a = U (d-a+1) * twist F[X] := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [U,E,Ai,twist,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  constructor
  · simp only [S,← Matrix.mul_assoc, ha,Matrix.one_mul]
  · simp only [T,S,B,← Matrix.mul_assoc,he]

theorem transport (a d : F) (z : List F) (m : ℕ) :
    E d * S a d z ^ m = T a d z ^ m * E d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.mul_assoc,(identities a d z).2,
      ← Matrix.mul_assoc,← pow_succ]

theorem collect (a d : F) (z : List F) (m n : ℕ) :
    A F ^ (m+1) * S a d z ^ (n+1) =
      A F ^ m * B a z * T a d z ^ n * E d := by
  rw [pow_succ, pow_succ' _ n]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (A F), (identities a d z).1]
  simp only [Matrix.mul_assoc, transport]

def segment (a d : F) (z : List F) :=
  let e := d-a+1
  z ++ (e :: z).map Neg.neg ++ [e]

def mixed (a d : F) (z : List F) (m n : ℕ) :=
  [d] ++ (List.replicate n (segment a d z)).flatten ++ (z ++ [a]) ++ List.replicate m 1

theorem square_T (a d : F) (z : List F) :
    T a d z ^ 2 = ((-1 : F[X])^(z.length+1)) • lu_transfer (segment a d z) := by
  dsimp only [segment]
  rw [lu_transfer_append, lu_transfer_append,neg_transfer,List.length_cons,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  simp only [T,pow_two,lu_transfer,Matrix.one_mul,U,Matrix.mul_assoc]

theorem ones (F : Type) [Field F] (r : ℕ) :
    lu_transfer (List.replicate r (1:F)) = A F ^ r := by
  induction r with
  | zero => simp [lu_transfer]
  | succ n ih => rw [List.replicate_succ,lu_transfer,ih,pow_succ]; simp [A]

theorem mixed_matrix (a d : F) (z : List F) (m n : ℕ) :
    A F ^ (m+1) * S a d z ^ (2*n+1) =
    ((-1 : F[X]) ^ (z.length+1)) ^ n • (lu_transfer (mixed a d z m n) * twist F[X]) := by
  rw [collect,pow_mul,square_T,_root_.smul_pow]
  simp only [mixed,lu_transfer_append,ones,repeat_word,lu_transfer,B,E,U,Matrix.one_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem mixed_entries (a d : F) (z : List F) (m n : ℕ) (ha : a ≠ 0)
    (hd : d ≠ 0) (he : d-a+1 ≠ 0) (hz : ∀ x ∈ z, x ≠ 0) :
    (mixed a d z m n).length = (m+1) + (z.length+1)*(2*n+1) ∧
    ∀ x ∈ mixed a d z m n, x ≠ 0 := by
  have hh : ∀ x ∈ segment a d z, x ≠ 0 := by
    intro x hx
    simp only [segment,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil] at hx
    grind
  obtain ⟨h1,h2⟩ := replicate_info _ hh n
  constructor
  · simp only [mixed,List.length_append,List.length_replicate,h1]
    simp [segment]; ring
  · intro x hx
    simp only [mixed,List.mem_append,List.mem_cons,List.not_mem_nil,List.mem_replicate] at hx
    grind

theorem mixed_trace (p : ℕ) [Fact p.Prime] [CharP F p] (h2 : (2:F) ≠ 0)
    (a d : F) (z : List F)
    (ht : 2 * (A F * S a d z).trace = (A F).trace * (S a d z).trace)
    (hs : X^(z.length+1) ∣ (S a d z).trace)
    (r s m n : ℕ) (hm : p^r = m+1) (hn : p^s = 2*n+1) :
    let M := lu_transfer (mixed a d z m n)
    X ^ (p^r + (z.length+1)*p^s) ∣ M 0 0 - M 1 1 := by
  dsimp only
  have htA : (A F).trace = X := by simp [A,Matrix.trace_fin_two]
  have hpw := lu_trace_product_prime_powers p (A F) (S a d z) ht r s
  rw [htA,hm,hn,mixed_matrix,Matrix.trace_smul,smul_eq_mul] at hpw
  have hu : IsUnit (2 : F[X]) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2).map (C : F →+* F[X])
  have hu' : IsUnit (((-1 : F[X])^(z.length+1))^n) := (isUnit_one.neg.pow _).pow _
  have e : (lu_transfer (mixed a d z m n) * twist F[X]).trace =
      lu_transfer (mixed a d z m n) 0 0 - lu_transfer (mixed a d z m n) 1 1 := by
    simp [twist,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,sub_eq_add_neg]
  rw [← e,hm,hn,← hu'.dvd_mul_left,← hu.dvd_mul_left,hpw,pow_add,pow_mul]
  exact mul_dvd_mul dvd_rfl (pow_dvd_pow_of_dvd hs _)

end LUWalk

open Polynomial in
theorem lu_mixed_power_word {F : Type} [Field F] (p : ℕ)
    [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (a d : F) (z : List F) (ha : a ≠ 0)
    (hd : d ≠ 0) (he : d-a+1 ≠ 0) (hz : ∀ x ∈ z, x ≠ 0)
    (ht : 2 * (LUWalk.A F * LUWalk.S a d z).trace = (LUWalk.A F).trace * (LUWalk.S a d z).trace)
    (hs : X^(z.length+1) ∣ (LUWalk.S a d z).trace) (r s : ℕ) :
    ∃ w : List F, w.length = p^r + (z.length+1)*p^s ∧ (∀ x ∈ w, x ≠ 0) ∧
      X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1 := by
  have hp' : p.Prime := Fact.out
  have hne : ((2:ℕ) : F) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp'.two_le; omega)
  obtain ⟨n,hn⟩ := (hp'.odd_of_ne_two hp).pow (n:=s)
  have hm : p^r = (p^r-1)+1 := (Nat.sub_add_cancel (pow_pos hp'.pos r)).symm
  obtain ⟨hl,hz'⟩ := LUWalk.mixed_entries a d z (p^r-1) n ha hd he hz
  rw [← hm, ← hn] at hl
  refine ⟨_,hl,hz',?_⟩
  rw [hl]
  exact LUWalk.mixed_trace p (by simpa using hne) a d z ht hs r s _ n hm hn
