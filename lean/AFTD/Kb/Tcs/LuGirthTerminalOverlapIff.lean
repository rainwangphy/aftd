import AFTD.Prelude
import AFTD.Kb.Tcs.LuEdgeCycleExactSurvivors
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuPooledTerminalOverlap
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.Tcs.LuTraceGirth
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount

/-!
# lu_girth_terminal_overlap_iff

Topic: graphs   Node: c18cb21319a3

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

For any finite field F with 2 nonzero and natural n ≥ 5, the girth at dimension 2n−4 is 2n exactly when the pooled count at step n−5 is strictly below twice the count at n−4. That inequality also implies girth 2n at dimension 2n−5.
-/

open Polynomial Finset LUEdge in
theorem lu_girth_terminal_overlap_iff {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (n : ℕ) (hn : 5 ≤ n) :
    ((lazebnik_ustimenko_lambda_graph F (2*n-4)).girth=2*n ↔
      lu_pooled_survivor_count F n (n-5) < 2 * lu_pooled_survivor_count F n (n-4)) ∧
    (lu_pooled_survivor_count F n (n-5) < 2 * lu_pooled_survivor_count F n (n-4) →
      (lazebnik_ustimenko_lambda_graph F (2*n-5)).girth=2*n) := by
  classical
  let := Fintype.ofFinite F
  have h3 : 3 ≤ n := by omega
  have eq := lu_pooled_terminal_overlap h2 n hn
  have convertWord (h : lu_pooled_survivor_count F n (n-5) < 2 * lu_pooled_survivor_count F n (n-4))
      (k : ℕ) (hk : 2 ≤ k) (hkn : k+4=2*n ∨ k+5=2*n) :
      (lazebnik_ustimenko_lambda_graph F k).girth=2*n := by
    have pos : 0 < lu_pooled_survivor_count F n (n-3) := by omega
    rw [LUGap.pooled_eq h2 h3] at pos
    have gt : 1 < Nat.card F := by rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card
    have pc : 0 < Nat.card {w : List F // Pure n w} := by
      rw [LUGap.pure_eq h2 h3]
      exact Nat.mul_pos (by omega) pos
    obtain ⟨⟨w,hw,h0,d,hd,ht⟩⟩ := (Nat.card_pos_iff.mp pc).1
    rw [←hw] at ht hkn ⊢
    exact lu_trace_girth w d hd h0 (by rw [ht];exact dvd_mul_left _ _) k hk hkn
  refine ⟨⟨?_,fun h => convertWord h _ (by omega) (.inl (by omega))⟩,
    fun h => convertWord h _ (by omega) (.inr (by omega))⟩
  intro he
  obtain ⟨w,d,hw,h0,hd,ht⟩ := lu_cycle_half_trace (by omega : 2 ≤ 2*n-4)
      (show 2*n-4+4=2*n by omega) he
  have hp : Pure n w := ⟨hw,h0,d,hd,ht⟩
  obtain ⟨b,K,B,P,hk,hs,hl⟩ := of_pure h3 hp
  have pos : 0 < lu_pooled_survivor_count F n (n-3) := by
    rw [LUGap.pooled_eq h2 h3]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨K,mem_erase.mpr ⟨hk,mem_univ _⟩,card_pos.mpr ⟨(B,P),mem_filter.mpr
        ⟨(mem_states h2).mpr hs,LUGap.regular_of_link h3 hl⟩⟩⟩
  omega
