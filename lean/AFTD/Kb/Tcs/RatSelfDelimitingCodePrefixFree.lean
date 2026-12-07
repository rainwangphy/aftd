import AFTD.Prelude
import AFTD.Kb.Tcs.NatSelfDelimitingCodePrefixFree
import AFTD.Kb.Tcs.RatSelfDelimitingCode
import AFTD.Kb.Tcs.NatSelfDelimitingCode

/-!
# rat_self_delimiting_code_prefix_free

Topic: np_completeness   Node: dc573db40af3

Provenance: helper lemma. Original two-copy rotation reduction for OP-2182, arXiv:2611.27740, Section 4. The proof uses the precise scaled-rational frame encoding.

For rational numbers a and b and arbitrary bit suffixes, equality of the rational code for a followed by one suffix and the rational code for b followed by the other forces a=b and equality of the suffixes.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator

theorem rat_self_delimiting_code_prefix_free (a b : ℚ) (u v : List Bool)
    (h : rat_self_delimiting_code a ++ u = rat_self_delimiting_code b ++ v) : a = b ∧ u = v := by
  simp only [rat_self_delimiting_code, List.cons_append, List.nil_append, List.append_assoc,
    List.cons.injEq] at h
  obtain ⟨hs, h⟩ := h
  obtain ⟨hn, h⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
  obtain ⟨hd, huv⟩ := nat_self_delimiting_code_prefix_free _ _ _ _ h
  refine ⟨Rat.ext ?_ hd, huv⟩
  have hsg : a < 0 ↔ b < 0 := by simpa using hs
  have hsg' : a.num < 0 ↔ b.num < 0 := by simpa only [Rat.num_neg] using hsg
  omega
