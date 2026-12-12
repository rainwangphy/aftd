import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.Tcs.LuScaledTraceLift
import AFTD.Kb.Tcs.LuTraceGirth

/-!
# lu_girth_linear_fields

Topic: graphs   Node: cf154319a390

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Compare the families in its introduction and the lifting in arXiv:2611.32201. Strengthens the field-size range in lu_girth_large_fields for large n.

Let F be a finite field in universe zero exactly as in OP-3475 (F : Type 0, [Field F] [Finite F]). Let p be a natural number with [Fact p.Prime] [CharP F p] and p ≠ 2. For natural numbers k,n,s suppose k ≥ 2, either k+4 = 2*n*p^s or k+5 = 2*n*p^s, and either n ≤ 2 or 20*n < Nat.card F. Then the girth of lazebnik_ustimenko_lambda_graph F k is 2*n*p^s.
-/

namespace LUCount
open Polynomial

lemma starting_word {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (m : ℕ) (hm : 0 < m) (h : (m:F) ≠ 0) (hq : m ≤ 2 ∨ 20*m < Nat.card F) :
    ∃ (u : List F) (d : F), u.length = m ∧ (∀ x ∈ u, x ≠ 0) ∧ d ≠ 0 ∧
      X^u.length ∣ lu_transfer u 0 0 + C d * lu_transfer u 1 1 := by
  by_cases h1 : m=1
  · exact ⟨[1],1,by simp [h1],by simp,one_ne_zero,by simp [lu_transfer]⟩
  by_cases he : m=2
  · refine ⟨[1,1],-1,by simp [he],by simp,by simp,?_⟩
    simp [lu_transfer,pow_two]
  have hk : 2 ≤ 2*m-4 := by omega
  have hkm : 2*m-4+4=2*m := by omega
  have hg := lu_girth_linear_coprime h2 _ m hk (.inl hkm) (by omega) h
  obtain ⟨w,d,hw,hz,hd,ht⟩ := lu_cycle_half_trace hk hkm hg
  exact ⟨w,d,hw,hz,hd,by rw [hw,ht]; exact dvd_mul_left _ _⟩
end LUCount

theorem lu_girth_linear_fields (F : Type) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : p ≠ 2)
    (k n s : ℕ) (hk : 2 ≤ k) (hkn : k+4 = 2*n*p^s ∨ k+5 = 2*n*p^s)
    (hq : n ≤ 2 ∨ 20*n < Nat.card F) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*n*p^s := by
  have hn : n ≠ 0 := by intro e; simp [e] at hkn
  have h2 : (2:F) ≠ 0 := by
    have h := (Fact.out : p.Prime).two_le
    have hh : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide) hd;omega
    simpa using mt (CharP.cast_eq_zero_iff F p 2).mp hh
  obtain ⟨e,m,hm,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).ne_one
  have hl : m ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ⟨p^e,by rw [he,mul_comm]⟩
  obtain ⟨w,d,hw,hz,hd,ht⟩ := LUCount.starting_word h2 m (by
    by_contra! h;exact hm (by simp [show m=0 by omega]))
    (mt (CharP.cast_eq_zero_iff F p m).mp hm) (by omega)
  obtain ⟨u,hu,hz',ht'⟩ := lu_scaled_trace_lift p hp w d hd hz
    (by rw [hw];exact Nat.pos_of_ne_zero fun h => hm (by rw [h];exact dvd_zero p)) ht (e+s)
  have hl' : 2*n*p^s = 2*u.length := by rw [hu,hw,he,pow_add];ring
  rw [hl'] at hkn ⊢
  exact lu_trace_girth u d hd hz' ht' k hk hkn
