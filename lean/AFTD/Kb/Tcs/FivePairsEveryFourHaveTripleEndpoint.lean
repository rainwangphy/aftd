import AFTD.Prelude

/-!
# five_pairs_every_four_have_triple_endpoint

Topic: combinatorics   Node: 2e098599cd3f

Provenance: helper lemma. Structural reduction for the rooted 2-cut bottleneck of OP-2092; experiment 48814.

Let five indexed two-element sets be given. Suppose that after deleting any one set, some element appears in at least three of the remaining four. Then one element appears in at least four sets, or three distinct elements each appear in at least three sets.
-/

namespace FivePairsIn1467
open Finset

theorem five_pairs_every_four_have_triple_endpoint {V : Type*} [DecidableEq V] (E : Fin 5 → Finset V)
    (pairs : ∀ i, (E i).card = 2)
    (three_after_delete : ∀ i, ∃ x, 3 ≤ ((Finset.univ.erase i).filter (fun j => x ∈ E j)).card) :
    (∃ x, 4 ≤ (Finset.univ.filter (fun j => x ∈ E j)).card) ∨
    (∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      3 ≤ (Finset.univ.filter (fun j => x ∈ E j)).card ∧
      3 ≤ (Finset.univ.filter (fun j => y ∈ E j)).card ∧
      3 ≤ (Finset.univ.filter (fun j => z ∈ E j)).card) := by
  classical
  let I : V → Finset (Fin 5) := fun x => univ.filter (fun j => x ∈ E j)
  have erase_filter : ∀ x i, ((univ.erase i).filter (fun j => x ∈ E j)) = (I x).erase i := by
    intro x i
    ext j
    simp [I, and_comm, and_left_comm, and_assoc]
  by_cases h4 : ∃ x, 4 ≤ (I x).card
  · exact Or.inl h4
  · push_neg at h4
    have bound : ∀ x, (I x).card ≤ 3 := by intro x; have := h4 x; omega
    have find : ∀ i, ∃ x, (I x).card = 3 ∧ i ∉ I x := by
      intro i
      obtain ⟨x, hx⟩ := three_after_delete i
      rw [erase_filter] at hx
      have big : 3 ≤ (I x).card := hx.trans (card_le_card (erase_subset _ _))
      have eq : (I x).card = 3 := by have := bound x; omega
      refine ⟨x, eq, ?_⟩
      intro hi
      rw [card_erase_of_mem hi, eq] at hx
      omega
    obtain ⟨x, hx, _⟩ := find 0
    obtain ⟨i, hi⟩ : ∃ i, i ∈ I x := by
      apply card_pos.mp
      omega
    obtain ⟨y, hy, hiy⟩ := find i
    have hxy : x ≠ y := by intro h; subst y; exact hiy hi
    have overlap : ¬ Disjoint (I x) (I y) := by
      intro hd
      have h := card_union_of_disjoint hd
      rw [hx, hy] at h
      have limit := card_le_card (subset_univ (I x ∪ I y))
      simp only [card_univ, Fintype.card_fin] at limit
      omega
    obtain ⟨j, hjx, hjy⟩ := not_disjoint_iff.mp overlap
    obtain ⟨z, hz, hjz⟩ := find j
    have hxz : x ≠ z := by intro h; subst z; exact hjz hjx
    have hyz : y ≠ z := by intro h; subst z; exact hjz hjy
    exact Or.inr ⟨x, y, z, hxy, hxz, hyz,
      by simpa [I] using (show 3 ≤ (I x).card by omega),
      by simpa [I] using (show 3 ≤ (I y).card by omega),
      by simpa [I] using (show 3 ≤ (I z).card by omega)⟩

end FivePairsIn1467

theorem five_pairs_every_four_have_triple_endpoint {V : Type*} [DecidableEq V] (E : Fin 5 → Finset V)
    (pairs : ∀ i, (E i).card = 2)
    (three_after_delete : ∀ i, ∃ x, 3 ≤ ((Finset.univ.erase i).filter (fun j => x ∈ E j)).card) :
    (∃ x, 4 ≤ (Finset.univ.filter (fun j => x ∈ E j)).card) ∨
    (∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      3 ≤ (Finset.univ.filter (fun j => x ∈ E j)).card ∧
      3 ≤ (Finset.univ.filter (fun j => y ∈ E j)).card ∧
      3 ≤ (Finset.univ.filter (fun j => z ∈ E j)).card) := by
  exact FivePairsIn1467.five_pairs_every_four_have_triple_endpoint E pairs three_after_delete
