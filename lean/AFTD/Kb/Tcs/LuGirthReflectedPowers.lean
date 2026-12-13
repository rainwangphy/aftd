import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuFiveSevenMultipliers
import AFTD.Kb.Tcs.LuReflectedMultiplier
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuGirthSmoothParts
import AFTD.Kb.Tcs.LuGirthSmoothCofactor
import AFTD.Kb.Tcs.LuPeriodicRatio
import AFTD.Kb.Tcs.LuRatioSubstitution
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.LuGirthNormOneDivisors
import AFTD.Kb.Tcs.M

/-!
# lu_girth_reflected_powers

Topic: graphs   Node: 61b80baa24ee

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Compare arXiv:2611.32201 and lu_girth_smooth_parts.

Let F : Type 0 be a finite field of order q and odd prime characteristic p. Let d,m,r,a,b,t,s,k be natural numbers with d and m odd, d dividing q+1, m dividing (q−1)^r, and d m 5^a 7^b ≥ 3. If a is positive require 5 to be a square in F, and if b is positive require −7 to be a square in F. Suppose t is a proper divisor of q−1 or 60(t+1)<q. If k ≥ 2 and k+4 or k+5 equals 2 d m 5^a 7^b t p^s, the girth of lazebnik_ustimenko_lambda_graph F k equals that quantity.
-/

namespace LUFold
open Polynomial LUJac LUSplice
variable {F : Type} [Field F]

lemma power {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Symmetric F m) (a : ℕ)
    (ha : a=0 ∨ Multiplier F n) : Symmetric F (m*n^a) := by
  rcases ha with rfl | h'
  · simpa using h
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [pow_succ,← mul_assoc]
    exact h' _ (Nat.mul_pos hm (pow_pos hn a)) ih

lemma build_mul [Finite F] (h2 : (2:F) ≠ 0) (d m r a b : ℕ) (hd : Odd d) (hm : Odd m)
    (hd' : d ∣ Nat.card F+1) (hm' : m ∣ (Nat.card F-1)^r)
    (ha : a=0 ∨ IsSquare (5:F)) (hb : b=0 ∨ IsSquare (-(7:F))) :
    Symmetric F (d*m*5^a*7^b) := by
  have he : 0 < d*m := by obtain ⟨i,hi⟩ := hd.mul hm;omega
  have hu : Symmetric F (d*m) := by
    by_cases h : 3 ≤ d*m
    · exact LUSplice.build h2 d m r hd hm hd' hm' h
    have eq : d*m=1 := by obtain ⟨i,hi⟩ := hd.mul hm;omega
    rw [eq]
    exact ⟨[1],rfl,.singleton _,by simp,fun x _ => by simp [P,LUJac.M,Matrix.trace_fin_two]⟩
  obtain ⟨h5,h7⟩ := lu_five_seven_multipliers h2
  have hv := power he (by decide : 0 < 5) hu a (ha.imp_right h5)
  exact power (by positivity) (by decide : 0 < 7) hv b (hb.imp_right h7)

lemma extend_mul [Finite F] (h2 : (2:F) ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP F p] (m t : ℕ) (hm : 3 ≤ m) (h : Symmetric F m)
    (ht : (t ∣ Nat.card F-1 ∧ t < Nat.card F-1) ∨ 60*(t+1) < Nat.card F)
    (ht' : t ≠ 0) :
    ∃ w : List F, w.length=m*t ∧ Valid w := by
  rcases ht with ⟨hd,hl⟩ | hq
  · exact terminal h2 m (by omega) h t hd hl
  obtain ⟨e,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht' p (Fact.out : p.Prime).ne_one
  have hl : u ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht') ⟨p^e,by rw [he,mul_comm]⟩
  have hp := Nat.pos_of_ne_zero (show u ≠ 0 from fun e => hu (e ▸ dvd_zero p))
  have hh : ∃ (w : List F) (x r : F), w.length=u ∧ (∀ a ∈ w, a ≠ 0) ∧ (P X w).trace=X^u ∧
      x ≠ 0 ∧ LUThick.Ratio x r w r := by
    by_cases h4 : 4 ≤ u
    · exact lu_periodic_ratio F h2 u h4 (mt (CharP.cast_eq_zero_iff F p u).mp hu) (by omega)
    exact LUThick.small_ratio h2 u hp (by omega) (by omega)
  obtain ⟨v,x,b,hv,h0,ht,hx,hr⟩ := hh
  rw [← hv] at ht
  obtain ⟨w,hl,hv'⟩ := lu_ratio_substitution h2 _ (by omega) h v x b (by omega) h0 ht hx hr
  refine ⟨_,?_,LUTorus.repeat_valid w hv' p e⟩
  rw [(LUWalk.replicate_info w hv'.1 _).1,hl,hv,he]
  ring
end LUFold

theorem lu_girth_reflected_powers (F : Type) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (d m r a b t s k : ℕ) (hd : Odd d) (hm : Odd m)
    (hd' : d ∣ Nat.card F+1) (hm' : m ∣ (Nat.card F-1)^r)
    (ha : a=0 ∨ IsSquare (5:F)) (hb : b=0 ∨ IsSquare (-(7:F))) (h : 3 ≤ d*m*5^a*7^b)
    (ht : (t ∣ Nat.card F-1 ∧ t < Nat.card F-1) ∨ 60*(t+1) < Nat.card F)
    (hk : 2 ≤ k) (hkn : k+4 = 2*d*m*5^a*7^b*t*p^s ∨ k+5 = 2*d*m*5^a*7^b*t*p^s) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*d*m*5^a*7^b*t*p^s := by
  have h2 : (2:F) ≠ 0 := by
    have h' := (Fact.out : p.Prime).two_le
    have hh : ¬ p ∣ 2 := fun h₀ => by have := Nat.le_of_dvd (by decide) h₀;omega
    simpa using mt (CharP.cast_eq_zero_iff F p 2).mp hh
  have ht' : t ≠ 0 := by intro e;simp [e] at hkn
  have hu := LUFold.build_mul h2 d m r a b hd hm hd' hm' ha hb
  obtain ⟨w,hw,hv⟩ := LUFold.extend_mul h2 p _ t h hu ht ht'
  have hh : 2*d*m*5^a*7^b*t*p^s = 2*(List.replicate (p^s) w).flatten.length := by
    rw [(LUWalk.replicate_info w hv.1 _).1,hw];ring
  rw [hh] at hkn ⊢
  exact LUTorus.graph_of_valid _ (LUTorus.repeat_valid w hv p s) k hk hkn
