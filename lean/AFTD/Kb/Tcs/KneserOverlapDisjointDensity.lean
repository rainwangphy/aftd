import AFTD.Prelude

/-!
# kneser_overlap_disjoint_density

Topic: combinatorics   Node: 5ff04e32d8e5

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Shadow bound in the marked-head reduction.

Let U be a finite set of natural numbers and j,d natural numbers with j+d≤|U|. If X consists of j-subsets of U and Y is a finite family containing all d-subsets of U disjoint from at least one member of X, then |X| times binomial(|U|,d) is at most |Y| times binomial(|U|,j).
-/

open Finset in
theorem kneser_overlap_disjoint_density (U : Finset ℕ) {j d : ℕ} (hd : j+d ≤ U.card)
    (X Y : Finset (Finset ℕ)) (hx : X ⊆ U.powersetCard j)
    (hy : ∀ A ∈ X, ∀ T ∈ U.powersetCard d, Disjoint A T → T ∈ Y) :
    X.card * U.card.choose d ≤ Y.card * U.card.choose j := by
  classical
  let Z := Y ∩ U.powersetCard d
  let r (A T : Finset ℕ) := Disjoint A T
  have row (Q : Finset (Finset ℕ)) (A) (ha : A ∈ U.powersetCard j)
      (all : ∀ T ∈ U.powersetCard d, Disjoint A T → T ∈ Q)
      (sub : Q ⊆ U.powersetCard d) :
      (Q.bipartiteAbove r A).card = (U.card-j).choose d := by
    obtain ⟨a,c⟩ := mem_powersetCard.mp ha
    have eq : Q.bipartiteAbove r A = (U \ A).powersetCard d := by
      ext T
      constructor
      · intro h
        obtain ⟨q,dj⟩ := mem_filter.mp h
        obtain ⟨u,v⟩ := mem_powersetCard.mp (sub q)
        exact mem_powersetCard.mpr ⟨fun _ h => mem_sdiff.mpr ⟨u h,disjoint_right.mp dj h⟩,v⟩
      intro h
      obtain ⟨u,v⟩ := mem_powersetCard.mp h
      have dj : Disjoint A T := disjoint_right.mpr fun _ h => (mem_sdiff.mp (u h)).2
      exact mem_filter.mpr ⟨all T (mem_powersetCard.mpr ⟨u.trans sdiff_subset,v⟩) dj,dj⟩
    rw [eq,card_powersetCard,card_sdiff_of_subset a,c]
  have col (T) (ht : T ∈ U.powersetCard d) :
      ((U.powersetCard j).bipartiteBelow r T).card = (U.card-d).choose j := by
    obtain ⟨a,c⟩ := mem_powersetCard.mp ht
    have eq : (U.powersetCard j).bipartiteBelow r T = (U \ T).powersetCard j := by
      ext A
      constructor
      · intro h
        obtain ⟨q,dj⟩ := mem_filter.mp h
        obtain ⟨u,v⟩ := mem_powersetCard.mp q
        exact mem_powersetCard.mpr ⟨fun _ h => mem_sdiff.mpr ⟨u h,disjoint_left.mp dj h⟩,v⟩
      intro h
      obtain ⟨u,v⟩ := mem_powersetCard.mp h
      have dj : Disjoint A T := disjoint_left.mpr fun _ h => (mem_sdiff.mp (u h)).2
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨u.trans sdiff_subset,v⟩,dj⟩
    rw [eq,card_powersetCard,card_sdiff_of_subset a,c]
  have whole : U.card.choose j * (U.card-j).choose d =
      U.card.choose d * (U.card-d).choose j := by
    rw [← card_powersetCard j U,← card_powersetCard d U]
    exact card_mul_eq_card_mul r
      (fun A h => row _ _ h (fun _ h _ => h) Subset.rfl) col
  have local' : X.card * (U.card-j).choose d ≤ Z.card * (U.card-d).choose j := by
    apply card_mul_le_card_mul r
    · intro A h
      exact (row Z _ (hx h) (fun T t q => mem_inter.mpr ⟨hy A h T t q,t⟩) inter_subset_right).ge
    intro T h
    rw [← col T (mem_inter.mp h).2]
    exact card_le_card (filter_subset_filter _ hx)
  have step := Nat.mul_le_mul_left (U.card.choose d) local'
  rw [← mul_assoc,mul_left_comm _ Z.card,← whole,← mul_assoc Z.card] at step
  have le := Nat.le_of_mul_le_mul_right step
    (Nat.choose_pos (by omega : d ≤ U.card-j))
  exact (by rw [mul_comm]; exact le.trans (Nat.mul_le_mul_right _ (card_le_card inter_subset_left)))
