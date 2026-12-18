import AFTD.Prelude

/-!
# split_sides_peripheral_card

Topic: combinatorics   Node: 95918643e115

Provenance: helper lemma. step towards two_weakly_compatible_split_system_exact_maximum

The subsets of Fin n that omit the label 0 and have cardinality at most 2 or at least n-2 number exactly (n-1)(n-2)/2 + 2n = C(n-1,2) + 2n, for n at least 5.
-/

/-- Counting lemma: the peripheral sides of Fin n (cardinality at most 2, or at least n-2) number (n-1)(n-2)/2 + 2n. -/
theorem split_sides_peripheral_card (n : ℕ) (hn : 5 ≤ n) :
    (((Finset.univ : Finset (Fin n)).erase ⟨0, by omega⟩).powerset.filter
        (fun B => B.card ≤ 2 ∨ n - 2 ≤ B.card)).card = (n - 1) * (n - 2) / 2 + 2 * n := by
  let U := (Finset.univ : Finset (Fin n)).erase ⟨0,by omega⟩
  let K := [0,1,2,n-2,n-1]
  have hU : U.card = n-1 := by simp [U]
  have eq : U.powerset.filter (fun B => B.card ≤ 2 ∨ n - 2 ≤ B.card) =
      K.toFinset.biUnion (fun i => U.powersetCard i) := by
    ext B
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_biUnion,List.mem_toFinset,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hs,hm⟩
      have hk := Finset.card_le_card hs
      exact ⟨B.card,by simp only [K,List.mem_cons,List.not_mem_nil,or_false]; omega,hs,rfl⟩
    · rintro ⟨i,hi,hs,hb⟩
      simp [K] at hi
      exact ⟨hs,by omega⟩
  have hK : K.Nodup := by simp [K]; omega
  rw [eq,Finset.card_biUnion]
  · rw [List.sum_toFinset _ hK]
    simp [K,Finset.card_powersetCard,hU,show n-2=n-1-1 by omega,
      Nat.choose_symm (show 1 ≤ n-1 by omega),Nat.choose_two_right]
    omega
  · intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro B hi hj
    exact h ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
