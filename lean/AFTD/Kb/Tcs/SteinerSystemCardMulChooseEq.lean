import AFTD.Prelude
import AFTD.Kb.Tcs.BlockSubsetsIncidenceSum

/-!
# steiner_system_card_mul_choose_eq

Topic: combinatorics   Node: dc862d018e46

Provenance: helper lemma. arXiv:2612.33827, Section 1 and Section 2

Let T be a family of k-element subsets of Fin n such that every t-element subset S of Fin n is contained in exactly one block of T. Then the cardinality of T multiplied by (k choose t) is equal to (n choose t).
-/

/-- A Steiner system S(t, k, n) on Fin n satisfies |T| * (k choose t) = (n choose t). -/
theorem steiner_system_card_mul_choose_eq
    (n k t : ℕ) (T : Finset (Finset (Fin n)))
    (hT_k : ∀ B ∈ T, B.card = k)
    (hT_st : ∀ S : Finset (Fin n), S.card = t → (T.filter (S ⊆ ·)).card = 1) :
    T.card * Nat.choose k t = Nat.choose n t := by
  rw [← block_subsets_incidence_sum n k t T hT_k]
  have h : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard t,
      (T.filter (S ⊆ ·)).card = 1 := by
    intro S hS
    exact hT_st S ((Finset.mem_powersetCard.mp hS).2)
  rw [Finset.sum_congr rfl h]
  simp [Finset.card_powersetCard]
