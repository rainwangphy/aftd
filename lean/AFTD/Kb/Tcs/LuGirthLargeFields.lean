import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuLargeFieldWord
import AFTD.Kb.Tcs.LuTraceGirth
import AFTD.Kb.Tcs.LuTransfer

/-!
# lu_girth_large_fields

Topic: graphs   Node: 10455286e5ad

Provenance: original. Related work: OP-3475, arXiv:2612.15984, Conjecture 1. Compare the families in its introduction, arXiv:2611.16470 and arXiv:2611.32201.

Let F be a finite field in universe zero exactly as in OP-3475 (F : Type 0, [Field F] [Finite F]) such that (2 : F) ≠ 0. Let k,n be natural numbers with 2 ≤ k, either k + 4 = 2*n or k + 5 = 2*n, and 8*n^2 ≤ Nat.card F. Then the girth (SimpleGraph.girth) of lazebnik_ustimenko_lambda_graph F k equals 2*n.
-/

theorem lu_girth_large_fields (F : Type) [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    (k n : ℕ) (hk : 2 ≤ k) (hkn : k+4 = 2*n ∨ k+5 = 2*n)
    (hq : 8*n^2 ≤ Nat.card F) :
    (lazebnik_ustimenko_lambda_graph F k).girth = 2*n := by
  obtain ⟨w,d,hl,hz,hd,ht⟩ := lu_large_field_word F h2 n (by omega) hq
  rw [← hl] at hkn ht ⊢
  exact lu_trace_girth w d hd hz ht k hk hkn
