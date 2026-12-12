import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuGirthMixedPrimePowers
import AFTD.Kb.Tcs.LuMixedPowerWord
import AFTD.Kb.Tcs.LuSignedTraceGirth
import AFTD.Kb.Tcs.LuOddDoubling
import AFTD.Kb.Tcs.LuTransfer

/-!
# lu_girth_doubled_mixed_powers

Topic: graphs   Node: 12d1b0b8d288

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

Over any finite field of odd prime characteristic p and cardinality greater than five, the graph in dimension k ≥ 2 has girth 4(p^r+2p^s) whenever k+4 or k+5 equals this number, for any natural numbers r,s.
-/

theorem lu_girth_doubled_mixed_powers (F : Type) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2) (hc : 5 < Nat.card F)
    (r s k : ℕ) (hk : 2 ≤ k)
    (hkn : k+4 = 4*(p^r + 2*p^s) ∨ k+5 = 4*(p^r + 2*p^s)) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 4*(p^r + 2*p^s) := by
  have h2 : (2:F) ≠ 0 := LUWalk.two_ne hp
  obtain ⟨a,b,d,ha,hb,hd,h1,h3⟩ := LUWalk.three_exists F hc h2
  have he : d-a+1 ≠ 0 := by rw [h3]; exact mul_ne_zero (mul_ne_zero h2 ha) hd
  obtain ⟨ht,hs⟩ := LUWalk.three_tail a b d h1 h3
  obtain ⟨w,hl,hz,hm⟩ := lu_mixed_power_word p hp a d [b] ha hd he (by simp [hb]) ht hs r s
  change w.length = p^r + 2*p^s at hl
  have ho : Odd w.length := by
    obtain ⟨t,ht⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp).pow (n:=r)
    exact ⟨t+p^s,by omega⟩
  obtain ⟨v,hv,hn,hv'⟩ := lu_odd_doubling w ho hz hm
  have hg := lu_signed_trace_girth F v hn hv' k hk (by omega)
  rw [hg]; omega
