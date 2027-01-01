import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.GoodsCountMatrixCode
import AFTD.Kb.Tcs.Ks2InstanceCodeInjective
import AFTD.Kb.Tcs.NatSelfDelimitingCodePrefixFree
import AFTD.Kb.Tcs.NatSelfDelimitingCode

/-!
# goods_count_matrix_code_injective

Topic: fair_division   Node: 645e03dd391e

Provenance: helper lemma. OP-4779, sanity check for the output encoding in the binary version of arXiv:2612.48002 §8.

For fixed dimensions, if the output codes of two count matrices agree, the matrices are equal.
-/

theorem goods_count_matrix_code_injective {n k : ℕ} (x y : Fin n → Fin k → ℕ)
    (h : goods_count_matrix_code x = goods_count_matrix_code y) : x = y := by
  let row := fun a : Fin k → ℕ => (List.ofFn a).flatMap nat_self_delimiting_code
  have rows (a b : Fin k → ℕ) (s t : List Bool) (e : row a ++ s = row b ++ t) :
      a = b ∧ s = t := by
    obtain ⟨eq,st⟩ := ks2_flat_code_prefix _ nat_self_delimiting_code_prefix_free
      (List.ofFn a) (List.ofFn b) s t (by simp) e
    exact ⟨List.ofFn_injective eq, st⟩
  have codes : (List.ofFn x).flatMap row ++ [] = (List.ofFn y).flatMap row ++ [] := by
    rw [List.append_nil, List.append_nil]
    exact h
  exact List.ofFn_injective (ks2_flat_code_prefix row rows _ _ _ _ (by simp) codes).1
