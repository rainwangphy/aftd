import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_oblivious_match

Topic: social_choice   Node: f71f6d9e0021

Provenance: helper lemma. OP-4157, IN-2930. Step in condorcet_oblivious_independent, the independent-input part of the one-voter sampling question in state/campaigns/condorcet_oblivious_sampling_ceiling.md.

Let n,k,R be natural numbers and l a rank in Fin n with 2k at most its index. Assume that n choose k equals nR and that for every rank a at least l the product (a+1-l)R is at most a choose k. There exists a function from all finite subsets of Fin n to Fin n assigning every k-subset an element outside it, strictly greater than every member whenever the output is at least l, with exactly R k-subsets per output.
-/

open Finset

theorem condorcet_oblivious_match (n k R : ℕ) (l : Fin n)
    (hsize : 2 * k ≤ l.val) (hR : n.choose k = n * R)
    (hren : ∀ a : Fin n, l ≤ a → (a.val + 1 - l.val) * R ≤ a.val.choose k) :
    ∃ g : Finset (Fin n) → Fin n,
      (∀ W : Finset (Fin n), W.card = k →
        g W ∉ W ∧ (l ≤ g W → ∀ x ∈ W, x < g W)) ∧
      (∀ a, (((univ : Finset (Fin n)).powersetCard k).filter (fun W => g W = a)).card = R) := by
  classical
  let U := (univ : Finset (Fin n)).powersetCard k
  let A (i : Fin n × Fin R) :=
    if i.1 < l then (univ.erase i.1).powersetCard k else (Iio i.1).powersetCard k
  have hU : #U = n * R := by simp [U, hR]
  have mem (i : Fin n × Fin R) (W : Finset (Fin n)) (hw : W ∈ A i) :
      W ∈ U ∧ i.1 ∉ W ∧ (l ≤ i.1 → ∀ x ∈ W, x < i.1) := by
    simp only [U, mem_powersetCard, subset_univ, true_and]
    unfold A at hw
    split_ifs at hw with h
    · obtain ⟨hs, he⟩ := mem_powersetCard.mp hw
      exact ⟨he, fun hx => (mem_erase.mp (hs hx)).1 rfl, fun hl => (h.not_ge hl).elim⟩
    · obtain ⟨hs, he⟩ := mem_powersetCard.mp hw
      exact ⟨he, fun hx => lt_irrefl _ (mem_Iio.mp (hs hx)),
        fun _ _ hx => mem_Iio.mp (hs hx)⟩
  have hall (S : Finset (Fin n × Fin R)) : #S ≤ #(S.biUnion A) := by
    by_cases cov : U ⊆ S.biUnion A
    · apply le_trans _ (card_le_card cov)
      rw [hU]
      simpa using card_le_univ S
    obtain ⟨W, hW, hmiss⟩ := not_subset.mp cov
    by_cases low : ∃ i ∈ S, i.1 < l
    · obtain ⟨i, hi, hil⟩ := low
      have hs : S ⊆ (W ∪ Ici l) ×ˢ (univ : Finset (Fin R)) := by
        intro j hj
        refine mem_product.mpr ⟨?_, mem_univ _⟩
        rcases le_or_gt l j.1 with hjl | hjl
        · exact mem_union_right _ (mem_Ici.mpr hjl)
        refine mem_union_left _ (by_contra fun h => hmiss (mem_biUnion.mpr ⟨j,hj,?_⟩))
        simp only [A, if_pos hjl, mem_powersetCard]
        exact ⟨fun x hx => mem_erase.mpr ⟨fun he => h (he ▸ hx), mem_univ _⟩,
          (mem_powersetCard.mp hW).2⟩
      have hn : 0 < n := by omega
      have count : (n-1).choose k = (n-k) * R := by
        apply Nat.mul_right_cancel hn
        have q := Nat.choose_mul_succ_eq (n-1) k
        rw [Nat.sub_add_cancel hn, hR] at q
        rw [q]
        ring
      have hwk := (mem_powersetCard.mp hW).2
      have hb : #(W ∪ Ici l) ≤ n-k := by
        have h := card_union_le W (Ici l)
        rw [Fin.card_Ici, hwk] at h
        omega
      calc
        #S ≤ #((W ∪ Ici l) ×ˢ (univ : Finset (Fin R))) := card_le_card hs
        _ ≤ (n-k)*R := by rw [card_product, card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ hb
        _ = #(A i) := by simp [A, hil, card_erase_of_mem (mem_univ _), count]
        _ ≤ _ := card_le_card (subset_biUnion_of_mem A hi)
    · by_cases he : S.Nonempty
      · obtain ⟨i, hi, hm⟩ := exists_max_image S Prod.fst he
        have hl (j) (hj : j ∈ S) : l ≤ j.1 := le_of_not_gt fun h => low ⟨j,hj,h⟩
        have hs : S ⊆ Icc l i.1 ×ˢ (univ : Finset (Fin R)) :=
          fun j hj => mem_product.mpr ⟨mem_Icc.mpr ⟨hl j hj, hm j hj⟩, mem_univ _⟩
        calc
          #S ≤ #(Icc l i.1 ×ˢ (univ : Finset (Fin R))) := card_le_card hs
          _ ≤ i.1.val.choose k := by
            rw [card_product, card_univ, Fintype.card_fin, Fin.card_Icc]
            exact hren _ (hl _ hi)
          _ = #(A i) := by simp [A, not_lt.mpr (hl i hi), Fin.card_Iio]
          _ ≤ _ := card_le_card (subset_biUnion_of_mem A hi)
      · simp [not_nonempty_iff_eq_empty.mp he]
  obtain ⟨f, hf, hA⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  have hsub : univ.image f ⊆ U := by
    intro W hw
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw
    exact (mem i _ (hA i)).1
  have eqU := eq_of_subset_of_card_le hsub (by rw [hU, card_image_of_injective _ hf]; simp)
  let g (W : Finset (Fin n)) := if h : ∃ i, f i = W then h.choose.1 else l
  have hg (i) : g (f i) = i.1 := by
    have h : ∃ j, f j = f i := ⟨i, rfl⟩
    simp only [g, dif_pos h, hf h.choose_spec]
  refine ⟨g, ?_, ?_⟩
  · intro W hw
    have hw' : W ∈ U := mem_powersetCard.mpr ⟨subset_univ _, hw⟩
    rw [← eqU] at hw'
    obtain ⟨i, _, rfl⟩ := mem_image.mp hw'
    rw [hg]
    exact (mem i _ (hA i)).2
  · intro a
    change #(U.filter (fun W => g W = a)) = R
    rw [← eqU, filter_image]
    have h : (univ : Finset (Fin n × Fin R)).filter (fun i => g (f i) = a) =
        {a} ×ˢ (univ : Finset (Fin R)) := by ext i; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true, hg]
    rw [h, card_image_of_injective _ hf]
    simp
