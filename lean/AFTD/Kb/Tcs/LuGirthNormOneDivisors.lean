import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuNormOneWeights
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuTraceGirth
import AFTD.Kb.Tcs.LuSignedTraceGirth
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.LuTraceProductPrimePowers
import AFTD.Kb.Tcs.LuGirthMixedPrimePowers

/-!
# lu_girth_norm_one_divisors

Topic: graphs   Node: 556c564ba6dd

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Compare the q−1 divisor families and the full q+1 case listed in its introduction and arXiv:2611.32201.

Let F be a finite field in universe zero (F : Type 0, [Field F] [Finite F]). Let p be a natural number with [Fact p.Prime] [CharP F p] and p ≠ 2. Write q = Nat.card F and suppose 4 ≤ q. Suppose n ≥ 3 divides q+1, s is a natural number and k ≥ 2 is a natural number such that k+4 or k+5 equals 2np^s. Then the girth of lazebnik_ustimenko_lambda_graph F k is 2np^s.
-/

namespace LUTorus
open Polynomial
variable {F : Type} [Field F]

theorem repeat_valid (w : List F) (hw : LUJac.Valid w) (p : ℕ) [Fact p.Prime]
    [CharP F p] (s : ℕ) : LUJac.Valid (List.replicate (p^s) w).flatten := by
  obtain ⟨hl,hz⟩ := LUWalk.replicate_info w hw.1 (p^s)
  refine ⟨hz,?_⟩
  intro x hx
  have ha (u v : List F) : LUJac.P x (u++v) = LUJac.P x v * LUJac.P x u := by
    induction u with
    | nil => simp [LUJac.P]
    | cons a u ih => rw [List.cons_append,LUJac.P,ih,LUJac.P,Matrix.mul_assoc]
  have hh (m : ℕ) : LUJac.P x (List.replicate m w).flatten = LUJac.P x w ^ m := by
    induction m with
    | zero => simp [LUJac.P]
    | succ m ih => rw [List.replicate_succ,List.flatten_cons,ha,ih,pow_succ]
  rw [hh,hl,pow_mul,LUWalk.frob_trace p,hw.2 x hx]

theorem graph_of_valid (w : List F) (hw : LUJac.Valid w)
    (k : ℕ) (hk : 2 ≤ k) (hkn : k+4 = 2*w.length ∨ k+5 = 2*w.length) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*w.length := by
  obtain ⟨v,d,r,hl,hz,he⟩ := LUJac.norm_aux w hw.1 1 one_ne_zero
  have h1 : LUJac.diag (1:F) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LUJac.diag]
  rw [h1,Matrix.mul_one] at he
  have hd : d ≠ 0 := by
    intro e
    have hp := (LUWalk.top v).1
    rw [he,e] at hp
    apply List.prod_ne_zero (fun ha => hz 0 ha rfl)
    simpa [LUJac.diag,Matrix.vecMul,dotProduct,Fin.sum_univ_two] using hp.symm
  rw [← hl] at hkn ⊢
  apply lu_trace_girth v d hd hz _ k hk hkn
  refine ⟨r*C d,?_⟩
  rw [he,hl,← hw.2 X (by simp)]
  simp [LUJac.diag,Matrix.trace_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

theorem full_length (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : p ≠ 2) (hc : 4 ≤ Nat.card F) (r s : ℕ) :
    ∃ w : List F, w.length = p^r + p^s ∧ (∀ a ∈ w, a ≠ 0) ∧
      X ^ w.length ∣ lu_transfer w 0 0 - lu_transfer w 1 1 := by
  classical
  let := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hc
  have h2 : (2:F) ≠ 0 := LUWalk.two_ne hp
  have hlt : ({0,1,-1} : Finset F).card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    have h := Finset.card_insert_le (0:F) {1,-1}
    have h' := Finset.card_insert_le (1:F) {-1}
    rw [Finset.card_singleton] at h'
    omega
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp at ht
  let a := (t+1)/(2*t)
  let d := (t-1)/2
  have ht0 := ht.1
  have ha : a ≠ 0 := div_ne_zero (by rw [← sub_neg_eq_add];exact sub_ne_zero.mpr ht.2.2)
    (mul_ne_zero h2 ht0)
  have hd : d ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht.2.1) h2
  have he : d-a+1=2*a*d := by unfold d a; field_simp; ring
  have hh : d-a+1 ≠ 0 := by rw [he];exact mul_ne_zero (mul_ne_zero h2 ha) hd
  have hs : (LUWalk.S a d []).trace = 2*C a*C d*X := by
    have e := congrArg (C : F →+* F[X]) he
    simp only [map_add,map_sub,map_mul,map_one,map_ofNat] at e
    simp [LUWalk.S,LUWalk.B,LUWalk.U,LUWalk.E,LUWalk.Ai,LUWalk.twist,lu_transfer,Matrix.trace_fin_two]
    linear_combination X*e
  have ht' : 2*(LUWalk.A F * LUWalk.S a d []).trace =
      (LUWalk.A F).trace * (LUWalk.S a d []).trace := by
    rw [hs,(LUWalk.identities a d []).1]
    simp [LUWalk.B,LUWalk.U,LUWalk.E,LUWalk.A,LUWalk.twist,lu_transfer,Matrix.trace_fin_two]
    ring
  have hX : X ^ (([] : List F).length+1) ∣ (LUWalk.S a d []).trace := by
    simp [hs]
  simpa using lu_mixed_power_word p hp a d [] ha hd hh (by simp) ht' hX r s
end LUTorus

theorem lu_girth_norm_one_divisors (F : Type) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (hc : 4 ≤ Nat.card F)
    (n s k : ℕ) (hn : 3 ≤ n) (hd : n ∣ Nat.card F + 1) (hk : 2 ≤ k)
    (hkn : k+4 = 2*(n*p^s) ∨ k+5 = 2*(n*p^s)) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*(n*p^s) := by
  rcases (Nat.le_of_dvd (Nat.succ_pos _) hd).eq_or_lt with e|e
  · let := Fintype.ofFinite F
    obtain ⟨r,_,hr⟩ := FiniteField.card F p
    rw [Nat.card_eq_fintype_card,hr] at e
    obtain ⟨w,hl,hz,ht⟩ := LUTorus.full_length F p hp hc (r.val+s) s
    have he : n*p^s = w.length := by rw [e,hl,pow_add,Nat.succ_eq_add_one];ring
    rw [he] at hkn ⊢
    exact lu_signed_trace_girth F w hz ht k hk hkn
  obtain ⟨w,hl,hw⟩ := lu_norm_one_weights F n hn hd e
  have he := (LUWalk.replicate_info w hw.1 (p^s)).1
  rw [hl] at he
  rw [← he] at hkn ⊢
  exact LUTorus.graph_of_valid _ (LUTorus.repeat_valid w hw p s) k hk hkn
