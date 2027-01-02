import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BivaluedMultiplicityInput
import AFTD.Kb.GameTheoryEconomics.GoodsCountMatrixCode
import AFTD.Kb.Tcs.NatSelfDelimitingCodeLength
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.RatSelfDelimitingCode

/-!
# goods_count_matrix_code_length_bound

Topic: fair_division   Node: 135b09d54f10

Provenance: helper lemma. IN-3834, OP-4779. For bivalued_binary_efx_po_polytime. Bit length for the self-delimiting input and output chosen for arXiv:2612.48002 Section 8.

For every supply vector m, rational matrix v and complete count matrix x, the length of goods_count_matrix_code x is at most the square of the length of bivalued_multiplicity_input m v. No positivity or bivalence is required.
-/

theorem goods_count_matrix_code_length_bound {n k : ℕ}
    (m : Fin k → ℕ) (v : Fin n → Fin k → ℚ) (x : Fin n → Fin k → ℕ)
    (h : ∀ j, ∑ i, x i j = m j) :
    (goods_count_matrix_code x).length ≤ (bivalued_multiplicity_input m v).length ^ 2 := by
  let B := ∑ j, (nat_self_delimiting_code (m j)).length
  let L := (bivalued_multiplicity_input m v).length
  have hl : L = (nat_self_delimiting_code n).length + (nat_self_delimiting_code k).length +
      B + ∑ i, ∑ j, (rat_self_delimiting_code (v i j)).length := by
    simp only [L, B, bivalued_multiplicity_input, List.length_append, List.length_flatMap,
      List.map_ofFn, Function.comp_def, List.sum_ofFn]
  have ho : (goods_count_matrix_code x).length ≤ n * B := by
    simp only [goods_count_matrix_code, List.length_flatMap, List.map_ofFn,
      Function.comp_def, List.sum_ofFn]
    refine le_trans (b := ∑ _i : Fin n, B) (Finset.sum_le_sum fun i _ => ?_) (by simp)
    unfold B
    apply Finset.sum_le_sum
    intro j _
    have hle : x i j ≤ m j := by
      rw [← h j]
      exact Finset.single_le_sum (f := fun a => x a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [nat_self_delimiting_code_length, Nat.size_eq_bits_len]
    have := Nat.size_le_size hle
    omega
  change _ ≤ L ^ 2
  by_cases hk : k = 0
  · subst k
    exact ho.trans (by simp [B])
  have hv : n ≤ ∑ i, ∑ j, (rat_self_delimiting_code (v i j)).length := by
    refine le_trans (b := ∑ _i : Fin n, 1) (by simp) ?_
    apply Finset.sum_le_sum
    intro i _
    let j : Fin k := ⟨0, by omega⟩
    have hp : 1 ≤ (rat_self_delimiting_code (v i j)).length := by
      simp only [rat_self_delimiting_code, List.length_append, List.length_cons, List.length_nil]
      omega
    exact hp.trans (Finset.single_le_sum (f := fun a => (rat_self_delimiting_code (v i a)).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  rw [pow_two]
  exact ho.trans (Nat.mul_le_mul (by omega) (by omega))
