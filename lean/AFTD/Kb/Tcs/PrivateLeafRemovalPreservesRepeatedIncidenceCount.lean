import AFTD.Prelude

/-!
# private_leaf_removal_preserves_repeated_incidence_count

Topic: graphs   Node: dffb9281855c

Provenance: helper lemma.

Removing leaves that occur in only one row preserves the repeated-incidence count of every subset of rows.
-/

theorem private_leaf_removal_preserves_repeated_incidence_count {H L : Type} [DecidableEq H] [DecidableEq L] (C S : Finset H) (N : H → Finset L) (sc : S ⊆ C) : let N' := fun i => (N i).filter (fun l => 2 ≤ (C.filter (fun k => l ∈ N k)).card); (∑ i ∈ S, (N i).card) + (S.biUnion N').card = (∑ i ∈ S, (N' i).card) + (S.biUnion N).card := by
  classical
  let N' : H → Finset L := fun i => (N i).filter (fun l => 2 ≤ (C.filter (fun k => l ∈ N k)).card)
  change (∑ i ∈ S, (N i).card) + (S.biUnion N').card = (∑ i ∈ S, (N' i).card) + (S.biUnion N).card
  have hN'_sub : ∀ i, N' i ⊆ N i := fun i => Finset.filter_subset _ _
  -- A private leaf occurring in row `i` but not in `N' i` occurs in no other row of `C`.
  have hprivate : ∀ i ∈ C, ∀ l, l ∈ N i → l ∉ N' i → ∀ j ∈ C, l ∈ N j → i = j := by
    intro i hiC l hli hni' j hjC hlj
    have hm : ¬ 2 ≤ (C.filter (fun k => l ∈ N k)).card := by
      intro h2
      exact hni' (Finset.mem_filter.mpr ⟨hli, h2⟩)
    have hle1 : (C.filter (fun k => l ∈ N k)).card ≤ 1 := by omega
    exact (Finset.card_le_one.mp hle1) i (Finset.mem_filter.mpr ⟨hiC, hli⟩)
      j (Finset.mem_filter.mpr ⟨hjC, hlj⟩)
  -- The sets `N i \ N' i` are pairwise disjoint over `i ∈ S`.
  have hdisj : (S : Set H).PairwiseDisjoint (fun i => N i \ N' i) := by
    intro i hi j hj hij
    show Disjoint (N i \ N' i) (N j \ N' j)
    rw [Finset.disjoint_left]
    intro l hli hlj
    rw [Finset.mem_sdiff] at hli hlj
    exact hij (hprivate i (sc hi) l hli.1 hli.2 j (sc hj) hlj.1)
  -- The removed leaves are exactly `(⋃ N) \ (⋃ N')`.
  have hUnion : S.biUnion (fun i => N i \ N' i) = S.biUnion N \ S.biUnion N' := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨i, hi, hli, hni'⟩
      refine ⟨⟨i, hi, hli⟩, ?_⟩
      rintro ⟨j, hj, hlj'⟩
      have hlj : l ∈ N j := hN'_sub j hlj'
      have hij : i = j := hprivate i (sc hi) l hli hni' j (sc hj) hlj
      rw [← hij] at hlj'
      exact hni' hlj'
    · rintro ⟨⟨i, hi, hli⟩, hnot⟩
      exact ⟨i, hi, hli, fun hni' => hnot ⟨i, hi, hni'⟩⟩
  have hUU' : S.biUnion N' ⊆ S.biUnion N := by
    intro l hl
    simp only [Finset.mem_biUnion] at hl ⊢
    obtain ⟨i, hi, hli⟩ := hl
    exact ⟨i, hi, hN'_sub i hli⟩
  have hcard_biUnion : (S.biUnion (fun i => N i \ N' i)).card = ∑ i ∈ S, (N i \ N' i).card :=
    Finset.card_biUnion hdisj
  -- The total number of removed leaves equals `|⋃ N| - |⋃ N'|`.
  have hEq : (∑ i ∈ S, (N i \ N' i).card) + (S.biUnion N').card = (S.biUnion N).card := by
    rw [← hcard_biUnion, hUnion]
    exact Finset.card_sdiff_add_card_eq_card hUU'
  have hsum : (∑ i ∈ S, (N i).card) = (∑ i ∈ S, (N' i).card) + ∑ i ∈ S, (N i \ N' i).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.card_sdiff_add_card_eq_card (hN'_sub i)
    omega
  calc
    (∑ i ∈ S, (N i).card) + (S.biUnion N').card
        = ((∑ i ∈ S, (N' i).card) + ∑ i ∈ S, (N i \ N' i).card) + (S.biUnion N').card := by rw [hsum]
    _ = (∑ i ∈ S, (N' i).card) + ((∑ i ∈ S, (N i \ N' i).card) + (S.biUnion N').card) := by rw [Nat.add_assoc]
    _ = (∑ i ∈ S, (N' i).card) + (S.biUnion N).card := by rw [hEq]
