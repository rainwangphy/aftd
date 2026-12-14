import AFTD.Prelude

/-!
# op3440_filtered_cyclic_charge

Topic: graphs   Node: 450a47174031

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend op3440_mixed_intersection_graded_set to arbitrary integral endpoint scores.

Let j permute X and let Y,B be subsets of X. Suppose a step outside B preserves membership in Y. For W contained in B and Y, sum the indicator of j(x) in Y plus the indicator of x in W over B. The sum is at least 2|W|, and at least |Y|+|W|−|X∖B|.
-/

theorem op3440_filtered_cyclic_charge {V : Type*} [DecidableEq V]
    (X Y B W : Finset V) (j : V → V)
    (hy : Y ⊆ X) (hb : B ⊆ X) (hw : W ⊆ Y) (hw' : W ⊆ B)
    (hj : ∀ x ∈ X, j x ∈ X) (hi : Set.InjOn j ↑X)
    (he : ∀ x ∈ X, x ∉ B → (x ∈ Y ↔ j x ∈ Y)) :
    let p := ∑ x ∈ B, ((if j x ∈ Y then 1 else 0 : ℕ) + (if x ∈ W then 1 else 0 : ℕ))
    2 * W.card ≤ p ∧ Y.card + W.card ≤ p + (X.card - B.card) := by
  classical
  intro p
  have perm : X.image j = X := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hj) (Finset.card_image_of_injOn hi).ge
  let f := fun x => if x ∈ Y then 1 else (0 : ℕ)
  have hh : ∑ x ∈ X, f (j x) = ∑ x ∈ X, f x := by rw [← Finset.sum_image hi, perm]
  have hc : ∑ x ∈ X \ B, f (j x) = ∑ x ∈ X \ B, f x := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
    simp only [f,← he x hx hx']
  have h1 := Finset.sum_sdiff (f := f) hb
  have h2 := Finset.sum_sdiff (f := fun x => f (j x)) hb
  have eq : ∑ x ∈ B, f (j x) = ∑ x ∈ B, f x := by rw [hc,hh,h1.symm] at h2; exact Nat.add_left_cancel h2
  have hW : B.filter (fun x => x ∈ W) = W := by
    ext x
    exact Finset.mem_filter.trans ⟨fun h => h.2,fun h => ⟨hw' h,h⟩⟩
  have h3 : W ⊆ B.filter (fun x => x ∈ Y) := fun _ h => Finset.mem_filter.mpr ⟨hw' h,hw h⟩
  have h4 : Y ⊆ B.filter (fun x => x ∈ Y) ∪ (X \ B) := by
    intro x hx
    by_cases h : x ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hx⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy hx,h⟩)
  have h5 := (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
  rw [Finset.card_sdiff_of_subset hb] at h5
  have h6 := Finset.card_le_card h3
  have hp : p = (B.filter (fun x => x ∈ Y)).card + W.card := by
    unfold p
    rw [Finset.sum_add_distrib]
    unfold f at eq
    rw [eq,← Finset.sum_filter,← Finset.sum_filter,hW]
    simp
  omega
