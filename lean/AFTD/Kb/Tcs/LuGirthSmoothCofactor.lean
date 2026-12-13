import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuPeriodicRatio
import AFTD.Kb.Tcs.LuRatioSubstitution
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuGirthSmoothParts
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.LuGirthNormOneDivisors
import AFTD.Kb.Tcs.LuGirthLinearFields
import AFTD.Kb.Tcs.M

/-!
# lu_girth_smooth_cofactor

Topic: graphs   Node: 0145cfcab464

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Compare arXiv:2611.32201 and the earlier lu_girth_linear_fields and lu_girth_smooth_parts.

Let F be a finite field in universe zero as in OP-3475 (F : Type 0, [Field F] [Finite F]), with q = Nat.card F. Let p be a natural number with [Fact p.Prime] [CharP F p] and p ≠ 2. Let d,m,r,n,s,k be natural numbers. Suppose that d and m are odd, d divides q+1, m divides (q−1)^r, and 60*(n+1) < q. Suppose k ≥ 2 and either k+4 = 2*d*m*n*p^s or k+5 = 2*d*m*n*p^s. Then the girth of lazebnik_ustimenko_lambda_graph F k is 2*d*m*n*p^s.
-/

namespace LUThick
open Polynomial LUJac
variable {F : Type} [Field F] [Finite F]

lemma small_ratio (h2 : (2:F) ≠ 0) (n : ℕ) (hn : 0 < n) (hm : n ≤ 3) (hq : 5 < Nat.card F) :
    ∃ (w : List F) (x r : F), w.length=n ∧ (∀ a ∈ w, a ≠ 0) ∧ (P X w).trace=X^n ∧
      x ≠ 0 ∧ Ratio x r w r := by
  classical
  let := Fintype.ofFinite F
  let S : Finset F := {0,1,-1,2,1/2}
  have hl : S.card ≤ 5 := by
    unfold S
    apply le_trans (Finset.card_insert_le ..)
    apply Nat.add_le_add_right
    apply le_trans (Finset.card_insert_le ..)
    apply Nat.add_le_add_right
    apply le_trans (Finset.card_insert_le ..)
    apply Nat.add_le_add_right
    apply le_trans (Finset.card_insert_le ..)
    simp
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card (show S.card < (Finset.univ : Finset F).card by
    rw [Finset.card_univ,← Nat.card_eq_fintype_card];omega)
  simp [S] at ha
  obtain ⟨h0,h1,hneg,htwo,hd⟩ := ha
  rw [← one_div] at hd
  have he : 1-2*a ≠ 0 := sub_ne_zero.mpr fun e => hd ((eq_div_iff h2).mpr (by rw [mul_comm,← e]))
  have hp := sub_ne_zero.mpr (Ne.symm h1)
  rcases (show n=1 ∨ n=2 ∨ n=3 by omega) with rfl|rfl|rfl
  · exact ⟨[a*(1-a)],1,a,rfl,by simp [h0,hp],by simp [P,LUJac.M,Matrix.trace_fin_two],
      one_ne_zero,⟨a,rfl,rfl⟩⟩
  · let b := -a/(1-2*a)
    have hb : b ≠ 0 := div_ne_zero (neg_ne_zero.mpr h0) he
    have hc : a*(1-b) + b*(1-a) = 0 := by
      have eq : (1-2*a)*b= -a := mul_div_cancel₀ _ he
      linear_combination eq
    have hd : a*(1-b) = -(b*(1-a)) := eq_neg_of_add_eq_zero_left hc
    refine ⟨[a*(1-b),b*(1-a)],1,a,rfl,by simp [hd,hb,hp],?_,one_ne_zero,⟨b,rfl,a,rfl,rfl⟩⟩
    rw [hd]
    simp [P,LUJac.M,Matrix.trace_fin_two];ring
  · let b := a*(a-2)/(1-2*a)
    have hb : b ≠ 0 := div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr htwo)) he
    have hc : a*(1-a)+a*(1-b)+b*(1-a)=0 := by
      have eq : (1-2*a)*b=a*(a-2) := mul_div_cancel₀ _ he
      linear_combination eq
    have hb' : 1-b ≠ 0 := by
      intro e
      rw [sub_eq_zero] at e
      have hv := (div_eq_iff he).mp (show a*(a-2)/(1-2*a)=1 from e.symm)
      have hh : a+1 ≠ 0 := fun hh => hneg (eq_neg_of_add_eq_zero_left hh)
      apply mul_ne_zero (sub_ne_zero.mpr h1) hh
      linear_combination hv
    refine ⟨[a*(1-a),a*(1-b),b*(1-a)],1,a,rfl,by simp [h0,hp,hb,hb'],?_,
      one_ne_zero,⟨a,rfl,b,rfl,a,rfl,rfl⟩⟩
    have hh := congrArg (C : F →+* F[X]) hc
    simp [P,LUJac.M,Matrix.trace_fin_two] at hh ⊢
    linear_combination -X * hh

lemma inflated (h2 : (2:F) ≠ 0) (d m r n : ℕ) (hd : Odd d) (hm : Odd m)
    (hd' : d ∣ Nat.card F+1) (hm' : m ∣ (Nat.card F-1)^r) (h : 3 ≤ d*m)
    (hn : 0 < n) (hc : (n:F) ≠ 0) (hq : 60*(n+1) < Nat.card F) :
    ∃ w : List F, w.length = d*m*n ∧ Valid w := by
  have hw := LUSplice.build h2 d m r hd hm hd' hm' h
  have aux : ∃ (w : List F) (x r : F), w.length=n ∧ (∀ a ∈ w, a ≠ 0) ∧ (P X w).trace=X^n ∧
      x ≠ 0 ∧ Ratio x r w r := by
    by_cases h4 : 4 ≤ n
    · exact lu_periodic_ratio F h2 n h4 hc hq
    exact small_ratio h2 n hn (by omega) (by omega)
  obtain ⟨u,x,b,hu,h0,ht,hx,hr⟩ := aux
  rw [← hu] at ht
  obtain ⟨w,hl,hv⟩ := lu_ratio_substitution h2 _ (by omega) hw u x b (by omega) h0 ht hx hr
  exact ⟨w,by rw [hl,hu],hv⟩
end LUThick

theorem lu_girth_smooth_cofactor (F : Type) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (d m r n s k : ℕ) (hd : Odd d) (hm : Odd m)
    (hd' : d ∣ Nat.card F+1) (hm' : m ∣ (Nat.card F-1)^r)
    (hq : 60*(n+1) < Nat.card F)
    (hk : 2 ≤ k) (hkn : k+4 = 2*d*m*n*p^s ∨ k+5 = 2*d*m*n*p^s) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*d*m*n*p^s := by
  have h2 : (2:F) ≠ 0 := by
    have h' := (Fact.out : p.Prime).two_le
    have hh : ¬ p ∣ 2 := fun h₀ => by have := Nat.le_of_dvd (by decide) h₀;omega
    simpa using mt (CharP.cast_eq_zero_iff F p 2).mp hh
  have hn : n ≠ 0 := by intro e;simp [e] at hkn
  by_cases h : 3 ≤ d*m
  · obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).ne_one
    have hl : u ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨p^e,by rw [he,mul_comm]⟩
    obtain ⟨w,hw,hv⟩ := LUThick.inflated h2 d m r u hd hm hd' hm' h
      (Nat.pos_of_ne_zero fun hh => hu (hh ▸ dvd_zero p))
      (mt (CharP.cast_eq_zero_iff F p u).mp hu) (by omega)
    have hh : 2*d*m*n*p^s = 2*(List.replicate (p^(e+s)) w).flatten.length := by
      rw [(LUWalk.replicate_info w hv.1 _).1,hw,he,pow_add];ring
    rw [hh] at hkn ⊢
    exact LUTorus.graph_of_valid _ (LUTorus.repeat_valid w hv p (e+s)) k hk hkn
  have he : d*m=1 := by obtain ⟨j,hj⟩ := hd.mul hm;omega
  rw [mul_assoc 2 d m,he,mul_one] at hkn ⊢
  exact lu_girth_linear_fields F p hp k n s hk hkn (.inr (by omega))
