import AFTD.Prelude

/-!
# block_subsets_incidence_sum

Topic: combinatorics   Node: 1fda4f7226eb

Provenance: helper lemma. arXiv:2612.33827, Section 2, equation (1)

Let T be a family of k-element subsets of Fin n, where each B ∈ T has cardinality k. Then the sum over all t-element subsets S of Fin n of the number of blocks in T containing S is equal to the cardinality of T multiplied by (k choose t).
-/

open scoped BigOperators in
/-- Double counting t-subsets: sum of incidences over all t-subsets equals |T| * (k choose t). -/
theorem block_subsets_incidence_sum
    (n k t : ℕ) (T : Finset (Finset (Fin n)))
    (hT_k : ∀ B ∈ T, B.card = k) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t, (T.filter (S ⊆ ·)).card =
      T.card * Nat.choose k t := by
  let U : Finset (Fin n) := Finset.univ
  calc
    ∑ S ∈ U.powersetCard t, (T.filter (S ⊆ ·)).card
        = ∑ B ∈ T, ((U.powersetCard t).filter (· ⊆ B)).card := by
          simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
            (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
              (s := U.powersetCard t) (t := T) (r := fun S B => S ⊆ B))
    _ = ∑ B ∈ T, Nat.choose k t := by
          apply Finset.sum_congr rfl
          intro B hB
          have h : ((U.powersetCard t).filter (· ⊆ B)) = B.powersetCard t := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_powersetCard, U, Finset.subset_univ,
              true_and]
            tauto
          rw [h, Finset.card_powersetCard, hT_k B hB]
    _ = T.card * Nat.choose k t := by
          simp
