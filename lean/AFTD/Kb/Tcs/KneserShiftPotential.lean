import AFTD.Prelude

/-!
# kneser_shift_potential

Topic: combinatorics   Node: 3a585bea48d7

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts for two intersecting families, arXiv:2612.43430, and the prefix-count order.

Compression on natural-number positions toward a point with smaller weight never increases the total weight of incidences and is strictly improving unless it fixes the family.
-/

open Finset in
theorem kneser_shift_potential {i j : ℕ} (R : Finset (Finset ℕ)) (f : ℕ → ℕ)
    (hij : f i < f j) :
    (∑ X ∈ UV.compression {i} {j} R, ∑ x ∈ X, f x) ≤ (∑ X ∈ R, ∑ x ∈ X, f x) ∧
    ((∑ X ∈ UV.compression {i} {j} R, ∑ x ∈ X, f x) = (∑ X ∈ R, ∑ x ∈ X, f x) →
      UV.compression {i} {j} R = R) := by
  by_cases hs : UV.compression {i} {j} R = R
  · exact ⟨by simp [hs], fun _ => hs⟩
  have hlt : (∑ X ∈ UV.compression {i} {j} R, ∑ x ∈ X, f x) <
      (∑ X ∈ R, ∑ x ∈ X, f x) := by
    rw [UV.compression] at hs ⊢
    have hpart : {X ∈ R | UV.compress {i} {j} X ∈ R} ∪
        {X ∈ R | UV.compress {i} {j} X ∉ R} = R := filter_union_filter_not_eq _ _
    have hm : {X ∈ R | UV.compress {i} {j} X ∉ R}.Nonempty := by
      contrapose! hs
      rw [filter_image, hs, image_empty, union_empty]
      rwa [hs, union_empty] at hpart
    rw [sum_union UV.compress_disjoint]
    conv_rhs => rw [← hpart]
    rw [sum_union (disjoint_filter_filter_not _ _ _), add_lt_add_iff_left,
      filter_image, sum_image UV.compress_injOn]
    refine sum_lt_sum_of_nonempty hm fun A hA => ?_
    obtain ⟨ha, hn⟩ := mem_filter.mp hA
    have hne : UV.compress {i} {j} A ≠ A := by
      intro he
      apply hn
      rw [he]
      exact ha
    change (∑ x ∈ UV.compress {i} {j} A, f x) < ∑ x ∈ A, f x
    rw [UV.compress] at hne ⊢
    split_ifs at hne ⊢ with h
    · have hi : i ∉ A := disjoint_singleton_left.mp h.1
      have hj : j ∈ A := singleton_subset_iff.mp h.2
      rw [sup_eq_union, union_singleton, sdiff_singleton_eq_erase]
      have he := sum_erase_add (insert i A) f (mem_insert_of_mem hj)
      rw [sum_insert hi] at he
      omega
    · exact (hne rfl).elim
  exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
