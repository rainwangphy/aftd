import AFTD.Prelude
import AFTD.Kb.Tcs.IsSunflower

/-!
# coloring_profile_all_common_or_private

Topic: information   Node: a75e5e4cad13

Provenance: helper lemma. Disjoint signatures and the independence polynomial toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

Let F be t ≥ 2 distinct c-element subsets of Fin q. If no symbol occurs in at least two but fewer than t rows, then F is a sunflower with some core size strictly less than c.
-/

open Finset in
theorem coloring_profile_all_common_or_private
    {t c q : ℕ} {F : Finset (Finset (Fin q))}
    (ht : 2 ≤ t) (hsize : ∀ I ∈ F, I.card = c) (hcard : F.card = t)
    (h : ¬∃ x : Fin q, 2 ≤ (F.filter (fun I => x ∈ I)).card ∧
        (F.filter (fun I => x ∈ I)).card < t) :
    ∃ K : Finset (Fin q), IsSunflower F K ∧ K.card < c := by
  let K : Finset (Fin q) := Finset.univ.filter (fun x => ∀ I ∈ F, x ∈ I)
  have hsun : IsSunflower F K := by
    dsimp [IsSunflower]
    constructor
    · intro A hA x hx
      simp only [K, mem_filter, mem_univ, true_and] at hx
      exact hx A hA
    · intro A hA B hB hne
      ext x
      simp only [mem_inter, K, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hxA, hxB⟩
        let S := F.filter (fun I => x ∈ I)
        have hAS : A ∈ S := mem_filter.mpr ⟨hA, hxA⟩
        have hBS : B ∈ S := mem_filter.mpr ⟨hB, hxB⟩
        have hsub : {A, B} ⊆ S := by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hAS
          · exact hBS
        have h2le : 2 ≤ S.card := by
          rw [← card_pair hne]
          exact card_le_card hsub
        have hnot : ¬ (2 ≤ S.card ∧ S.card < t) := fun hbad => h ⟨x, hbad⟩
        have hle : t ≤ S.card := by omega
        have hSsub : S ⊆ F := filter_subset _ _
        have hSeq : S = F := eq_of_subset_of_card_le hSsub (by omega)
        intro I hI
        have hIS : I ∈ S := hSeq ▸ hI
        exact (mem_filter.mp hIS).2
      · intro hx
        exact ⟨hx A hA, hx B hB⟩
  refine ⟨K, hsun, ?_⟩
  have hF_gt_one : 1 < F.card := by omega
  obtain ⟨A, hA, B, hB, hne⟩ := one_lt_card.mp hF_gt_one
  have hKA : K ⊆ A := hsun.1 A hA
  have hKB : K ⊆ B := hsun.1 B hB
  have hAc : A.card = c := hsize A hA
  have hBc : B.card = c := hsize B hB
  have hK_le : K.card ≤ c := by
    rw [← hAc]
    exact card_le_card hKA
  apply lt_of_le_of_ne hK_le
  intro hK_eq
  have hKA_eq : K = A := eq_of_subset_of_card_le hKA (by omega)
  have hKB_eq : K = B := eq_of_subset_of_card_le hKB (by omega)
  exact hne (hKA_eq.symm.trans hKB_eq)
