import AFTD.Prelude

/-!
# block_subsets_double_count

Topic: combinatorics   Node: 9a174577f05f

Provenance: helper lemma. scout/2612-33827-extremal-cover-free-families-as-block-designs.md:228

For any family T of k-subsets of an n-element set, the sum over all t-element subsets S of Fin n of the number of blocks in T containing S equals |T| * (k choose t).
-/

/-- Incidence double counting of t-subsets across blocks of uniform size k. -/
theorem block_subsets_double_count (n k t : ℕ) (T : Finset (Finset (Fin n)))
    (hT_k : ∀ B ∈ T, B.card = k) :
    (Finset.univ.filter (fun (S : Finset (Fin n)) => S.card = t)).sum (fun S => (T.filter (S ⊆ ·)).card) =
      T.card * Nat.choose k t := by
  have h1 : (Finset.univ.filter (fun (S : Finset (Fin n)) => S.card = t))
      = Finset.powersetCard t (Finset.univ : Finset (Fin n)) := by
    ext S
    simp
  rw [h1]
  calc
    ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)), (T.filter (S ⊆ ·)).card
        = ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
            ∑ B ∈ T, (if S ⊆ B then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [Finset.card_filter]
    _ = ∑ B ∈ T,
          ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
            (if S ⊆ B then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ B ∈ T, Nat.choose B.card t := by
          apply Finset.sum_congr rfl
          intro B hB
          rw [← Finset.card_filter]
          have hfilter : (Finset.powersetCard t (Finset.univ : Finset (Fin n))).filter
              (fun S => S ⊆ B) = Finset.powersetCard t B := by
            ext S
            simp [and_comm]
          rw [hfilter, Finset.card_powersetCard]
    _ = ∑ B ∈ T, Nat.choose k t := by
          apply Finset.sum_congr rfl
          intro B hB
          rw [hT_k B hB]
    _ = T.card * Nat.choose k t := by
          simp [Finset.sum_const]
