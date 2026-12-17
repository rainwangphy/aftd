import AFTD.Prelude
import AFTD.Kb.Tcs.LuTwoScaleGirthLimit
import AFTD.Kb.Tcs.LuThirteenMultiplier
import AFTD.Kb.Tcs.LuGirthReflectedPowers
import AFTD.Kb.Tcs.LuGirthSmoothParts
import AFTD.Kb.Tcs.LuGirthMixedPrimePowers
import AFTD.Kb.Tcs.LuFiveSevenMultipliers
import AFTD.Kb.Tcs.LuReflectedMultiplier
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.M

/-!
# lu_fixed_field_girth_limit

Topic: graphs   Node: 3f3650d16ca3

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Compare arXiv:2611.32201 on lifting and arXiv:2611.16470 on exact lengths. Experiments 65098, 65100, 65106 and 65107. Reuses the periodic multipliers of lu_girth_reflected_powers.

At every fixed finite field of odd order strictly greater than five, the girth of the Lambda graph divided by k tends to one as k tends to infinity. This is an asymptotic form of the exact girth conjecture. It does not cover order five.
-/

set_option maxHeartbeats 4200000
set_option maxRecDepth 5400
namespace LUGap
open LUSplice LUFold
variable {F : Type} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]

lemma first (F : Type) [Field F] : Symmetric F 1 :=
  ⟨[1],rfl,.singleton _,by simp,fun x _ => by simp [LUJac.P,LUJac.M,Matrix.trace_fin_two]⟩

lemma growAll {b : ℕ} (hb : 0< b) (hm : Multiplier F b) (i : ℕ) :
    Symmetric F (b^i) := by
  simpa using LUFold.power (by decide : 0<1) hb (first F) i (.inr hm)

lemma fermatMod (i : ℕ) :
    (2:ZMod 13)^(2^(i+2))+1=4 ∨ (2:ZMod 13)^(2^(i+2))+1=10 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show i+1+2=i+2+1 by omega,pow_succ 2 (i+2),pow_mul]
    generalize (2:ZMod 13)^(2^(i+2))=z at ih ⊢
    exact (by decide : ∀ a : ZMod 13, a+1=4 ∨ a+1=10 →
      a^2+1=4 ∨ a^2+1=10) z ih

lemma prime13 (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : 5< p) {a : ℕ} (he : p=2^a+1) :
    13< p ∧ IsSquare (13:F) := by
  have ph : Nat.Prime p := Fact.out
  obtain ⟨b,rfl⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2)
    (by intro h; simp [h] at he;omega : a≠0) (he ▸ ph)
  have hb : 2≤ b := by
    by_contra! e
    interval_cases b <;> norm_num at he <;> omega
  have pp : 13< p := by
    have v := Nat.pow_le_pow_right (by decide : 0<2) (Nat.pow_le_pow_right (by decide : 0<2) hb)
    norm_num at v
    omega
  refine ⟨pp,?_⟩
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hs : IsSquare (p : ZMod 13) := by
    have h := fermatMod (b-2)
    rw [Nat.sub_add_cancel hb] at h
    rw [he]
    push_cast
    rcases h with h|h
    · rw [h];exact ⟨2,by decide⟩
    rw [h];exact ⟨6,by decide⟩
  have u : IsSquare ((13:ℕ):ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by decide : 13%4=1) (by omega : p≠2)).mp hs
  obtain ⟨z,hz⟩ := u
  exact ⟨ZMod.castHom (dvd_refl p) F z,by
    have e := congrArg (ZMod.castHom (dvd_refl p) F) hz
    rw [map_natCast,map_mul] at e
    simpa using e⟩

lemma aux (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : p≠2) (hq : 5< Nat.card F) (h2 : (2:F)≠0) :
    ∃ b : ℕ, 1< b ∧ ¬p ∣ b ∧ ∀ i : ℕ, Symmetric F (b^i) := by
  have ph : Nat.Prime p := Fact.out
  have pp := ph.two_le
  have hd : p-1 ∣ Nat.card F-1 := by
    letI := Fintype.ofFinite F
    obtain ⟨j,_,eq⟩ := FiniteField.card F p
    rw [Nat.card_eq_fintype_card,eq]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  have np : ¬ p ∣ Nat.card F-1 := by
    have hv : (↑(Nat.card F-1):F) ≠ 0 := by
      letI := Fintype.ofFinite F
      rw [Nat.cast_sub (by omega),Nat.card_eq_fintype_card,FiniteField.cast_card_eq_zero,Nat.cast_one]
      simp
    exact fun h => hv ((CharP.cast_eq_zero_iff F p _).mpr h)
  obtain ⟨n,b,hb,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : Nat.card F-1≠0)
  by_cases l : b=1
  · rw [l,mul_one] at eq
    have hn : 3≤ n := by
      by_contra! h
      interval_cases n <;> norm_num at eq <;> omega
    have dv : 8 ∣ Nat.card F-1 := eq.symm ▸ (pow_dvd_pow 2 hn : 2^3 ∣ 2^n)
    obtain ⟨z,hz⟩ := LUSplice.roots F 8 (by decide) dv
    have hu : z^4= -1 := (hz.pow (by decide) (show 8=4*2 by decide)).eq_neg_one_of_two_right
    obtain ⟨five,seven⟩ := lu_five_seven_multipliers h2
    by_cases p3 : p=3
    · subst p
      have h : (3:F)=0 := by simpa using CharP.cast_eq_zero F 3
      have sq : IsSquare (5:F) := by
        refine ⟨z^2,?_⟩
        rw [←pow_two,←pow_mul,show 2*2=4 by decide,hu]
        linear_combination 2*h
      exact ⟨5,by decide,by decide,growAll (by decide) (five sq)⟩
    by_cases p5 : p=5
    · subst p
      have h : (5:F)=0 := by simpa using CharP.cast_eq_zero F 5
      have sq : IsSquare (-(7:F)) := by
        refine ⟨z+z^3,?_⟩
        linear_combination -(z^2+2)*hu - h
      exact ⟨7,by decide,by decide,growAll (by decide) (seven sq)⟩
    have p4 : p≠4 := by intro e;subst p;exact (by decide : ¬Nat.Prime 4) ph
    rw [eq] at hd
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    obtain ⟨big,sq⟩ := prime13 F p (by omega) (a:=a) (by omega)
    have h3 : (3:F)≠0 := by
      have h : ¬p∣3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      simpa using mt (CharP.cast_eq_zero_iff F p 3).mp h
    exact ⟨13,by decide,Nat.not_dvd_of_pos_of_lt (by decide) big,
      growAll (by decide) (lu_thirteen_multiplier h2 h3 sq)⟩
  have b3 : 3≤ b := by obtain ⟨j,hj⟩ := hb;omega
  have bd : b ∣ Nat.card F-1 := by rw [eq];exact dvd_mul_left _ _
  refine ⟨b,by omega,fun h => np (h.trans bd),?_⟩
  rintro (_|i)
  · rw [pow_zero];exact first F
  have hh : 3 ≤ 1*b^(i+1) := by
    rw [one_mul]
    exact b3.trans (Nat.le_self_pow (by omega) b)
  have h := LUSplice.build h2 1 (b^(i+1)) (i+1) odd_one hb.pow (one_dvd _)
    (pow_dvd_pow_of_dvd bd _) hh
  simpa using h

end LUGap

open Filter in
theorem lu_fixed_field_girth_limit (F : Type) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p≠2) (hq : 5<Nat.card F) :
    Tendsto (fun k : ℕ => ((lazebnik_ustimenko_lambda_graph F k).girth:ℝ)/k)
      atTop (nhds 1) := by
  have h2 : (2:F)≠0 := LUWalk.two_ne hp
  obtain ⟨b,hb,nd,sym⟩ := LUGap.aux F p hp hq h2
  apply lu_two_scale_girth_limit F p b hb nd
  intro h
  refine ⟨1,by decide,fun i _ => ?_⟩
  rw [one_mul]
  obtain ⟨w,l,_,v⟩ := sym i
  exact ⟨w,l,v⟩
