import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuFourTailExists
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.LuSignedTraceGirth

/-!
# lu_girth_mixed_prime_powers

Topic: graphs   Node: d2f115339f1c

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. New mixed families. Compare arXiv:2611.16470, arXiv:2611.32201 and the 2026-12-07 preprint at https://mathdiscoveries.org/results/lazebnik-ustimenko (v5, Proposition 17 and first open problem).

Let F be a finite field (F : Type, [Field F] [Finite F]) of prime characteristic p with p ≠ 2. Let d, r, s, k be natural numbers. Suppose either d = 2 and 5 < Nat.card F, or d = 3 and 13 ≤ p. Assume 2 ≤ k and either k + 4 = 2 * (p^r + d * p^s) or k + 5 = 2 * (p^r + d * p^s). Then the girth (SimpleGraph.girth) of lazebnik_ustimenko_lambda_graph F k equals 2 * (p^r + d * p^s).
-/

namespace LUWalk
open Polynomial
variable {F : Type} [Field F]

theorem three_tail (a b d : F) (h1 : b = a+d) (h2 : d-a+1 = 2*a*d) :
    2 * (A F * S a d [b]).trace = (A F).trace * (S a d [b]).trace ∧
    X^([b].length+1) ∣ (S a d [b]).trace := by
  have e1 := congrArg (C : F →+* F[X]) h1
  have e2 := congrArg (C : F →+* F[X]) h2
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat] at e1 e2
  have ht : (A F * S a d [b]).trace = C (a*b*d)*X^3 := by
    rw [(identities a d [b]).1]
    simp [B,U,E,lu_transfer,twist,Matrix.trace_fin_two,e1]
    ring
  have hs : (S a d [b]).trace = 2*C (a*b*d)*X^2 := by
    simp [S,Ai,B,U,E,lu_transfer,twist,Matrix.trace_fin_two]
    linear_combination X^2 * C b * e2
  rw [ht,hs,show (A F).trace = X by simp [A,Matrix.trace_fin_two]]
  exact ⟨by ring,dvd_mul_left _ _⟩

set_option maxHeartbeats 800000 in
theorem four_tail (a b c d : F)
    (h1 : a*b + a*d + c*d - b*c = 0)
    (h2 : b+d-a-c+1 = 0) (h3 : d-a+1 = 2*a*d) :
    2 * (A F * S a d [c,b]).trace = (A F).trace * (S a d [c,b]).trace ∧
    X^([c,b].length+1) ∣ (S a d [c,b]).trace := by
  have e1 := congrArg (C : F →+* F[X]) h1
  have e2 := congrArg (C : F →+* F[X]) h2
  have e3 := congrArg (C : F →+* F[X]) h3
  simp only [map_add,map_sub,map_mul,map_one,map_zero,map_ofNat] at e1 e2 e3
  have ht : (A F * S a d [c,b]).trace = C (a*b*c*d) * X^4 := by
    rw [(identities a d [c,b]).1]
    simp [B,U,E,lu_transfer,twist,Matrix.trace_fin_two]
    linear_combination X^2 * e1
  have hs : (S a d [c,b]).trace = 2*C (a*b*c*d)*X^3 := by
    simp [S,Ai,B,U,E,lu_transfer,twist,Matrix.trace_fin_two]
    linear_combination X * e2 + X^3 * C b * C c * e3
  rw [ht,hs,show (A F).trace = X by simp [A,Matrix.trace_fin_two]]
  exact ⟨by ring,dvd_mul_left _ _⟩

theorem three_exists (F : Type) [Field F] [Finite F] (hc : 5 < Nat.card F) (h2 : (2:F) ≠ 0) :
    ∃ a b d : F, a ≠ 0 ∧ b ≠ 0 ∧ d ≠ 0 ∧ b = a+d ∧ d-a+1 = 2*a*d := by
  classical
  let := Fintype.ofFinite F
  have ht : ∃ t : F, t^5 ≠ t := by
    by_contra! h
    have e := eq_zero_of_natDegree_lt_card_of_eval_eq_zero ((X:F[X])^5-X)
      Function.injective_id (by simp [h]) (by
        rw [Nat.card_eq_fintype_card] at hc
        exact lt_of_le_of_lt (natDegree_sub_le ..) (by simpa using hc))
    have hh := congrArg (fun p : F[X] => p.coeff 5) e
    simp [coeff_sub,coeff_X_pow,coeff_X] at hh
  obtain ⟨t,ht⟩ := ht
  have hne : t * (t-1) * (t+1) * (t^2+1) ≠ 0 := by
    convert sub_ne_zero.mpr ht using 1
    ring
  simp only [mul_ne_zero_iff] at hne
  obtain ⟨⟨⟨ht0,hm⟩,hp⟩,hs⟩ := hne
  refine ⟨(t+1)/(2*t),(t^2+1)/(2*t),(t-1)/2,
    div_ne_zero hp (mul_ne_zero h2 ht0),div_ne_zero hs (mul_ne_zero h2 ht0),
    div_ne_zero hm h2,?_,?_⟩ <;> field_simp <;> ring

theorem two_ne {p : ℕ} [Fact p.Prime] [CharP F p] (hp : p ≠ 2) : (2 : F) ≠ 0 := by
  have hne : ((2:ℕ) : F) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff F p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := (Fact.out : p.Prime).two_le; omega)
  simpa using hne

end LUWalk

theorem lu_girth_prime_powers_one_two (F : Type) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (hc : 5 < Nat.card F)
    (r s k : ℕ) (hk : 2 ≤ k)
    (hkn : k+4 = 2*(p^r + 2*p^s) ∨ k+5 = 2*(p^r + 2*p^s)) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*(p^r + 2*p^s) := by
  have h2 : (2:F) ≠ 0 := LUWalk.two_ne hp
  obtain ⟨a,b,d,ha,hb,hd,h1,h3⟩ := LUWalk.three_exists F hc h2
  have he : d-a+1 ≠ 0 := by rw [h3]; exact mul_ne_zero (mul_ne_zero h2 ha) hd
  obtain ⟨ht,hs⟩ := LUWalk.three_tail a b d h1 h3
  obtain ⟨w,hl,hz,hm⟩ := lu_mixed_power_word p hp a d [b] ha hd he (by simp [hb]) ht hs r s
  change w.length = p^r + 2*p^s at hl
  rw [← hl] at hkn ⊢
  exact lu_signed_trace_girth F w hz hm k hk hkn

theorem lu_girth_prime_powers_one_three (F : Type) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : 13 ≤ p)
    (r s k : ℕ) (hk : 2 ≤ k)
    (hkn : k+4 = 2*(p^r + 3*p^s) ∨ k+5 = 2*(p^r + 3*p^s)) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*(p^r + 3*p^s) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,h1,h2,h3⟩ := lu_four_tail_exists F p hp
  have hp' : p ≠ 2 := by omega
  have he : d-a+1 ≠ 0 := by rw [h3]; exact mul_ne_zero (mul_ne_zero (LUWalk.two_ne hp') ha) hd
  obtain ⟨ht,hs⟩ := LUWalk.four_tail a b c d h1 h2 h3
  obtain ⟨w,hl,hz,hm⟩ := lu_mixed_power_word p hp' a d [c,b] ha hd he (by simp [hb,hc]) ht hs r s
  change w.length = p^r + 3*p^s at hl
  rw [← hl] at hkn ⊢
  exact lu_signed_trace_girth F w hz hm k hk hkn

theorem lu_girth_mixed_prime_powers (F : Type) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (d r s k : ℕ) (hd : (d = 2 ∧ 5 < Nat.card F) ∨ (d = 3 ∧ 13 ≤ p)) (hk : 2 ≤ k)
    (hkn : k+4 = 2*(p^r + d*p^s) ∨ k+5 = 2*(p^r + d*p^s)) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*(p^r + d*p^s) := by
  rcases hd with ⟨rfl,hc⟩ | ⟨rfl,hp'⟩
  · exact lu_girth_prime_powers_one_two F p hp hc r s k hk hkn
  · exact lu_girth_prime_powers_one_three F p hp' r s k hk hkn
