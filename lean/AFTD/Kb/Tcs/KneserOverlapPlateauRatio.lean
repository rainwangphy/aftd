import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapTailStrict

/-!
# kneser_overlap_plateau_ratio

Topic: combinatorics   Node: 83e76a64de29

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Two opposite changes on a constant threshold component. The rank restriction was tested in experiment 94471.

For finite sets with indices at most q and binomial weights assume a weighted cut inequality. Any two subsets with no related pair have combined mass at most the target total. Each related pair weakly raises the index and for one source all neighbors raise it strictly. Reducing each index by one gives strictly larger target total, with index zero contributing zero.
-/

open Finset in
theorem kneser_overlap_plateau_ratio {q : ℕ} {α : Type*} (S T : Finset α)
    (u v : α → ℕ) (us : ∀ x ∈ S, u x ≤ q) (vt : ∀ y ∈ T, v y ≤ q)
    (rel : α → α → Prop)
    (cut : ∀ X ⊆ S, ∀ Y ⊆ T, (∀ x ∈ X, ∀ y ∈ Y, ¬rel x y) →
      (∑ x ∈ X, q.choose (u x)) + (∑ y ∈ Y, q.choose (v y)) ≤ ∑ y ∈ T, q.choose (v y))
    (rise : ∀ x ∈ S, ∀ y ∈ T, rel x y → u x ≤ v y)
    (strict : ∃ x ∈ S, ∀ y ∈ T, rel x y → u x < v y) :
    (∑ x ∈ S, if 0 < u x then q.choose (u x-1) else 0) <
      ∑ y ∈ T, if 0 < v y then q.choose (v y-1) else 0 := by
  classical
  have tail (X) (hx : X ⊆ S) (j : ℕ)
      (inc : ∀ x ∈ X, ∀ y ∈ T, rel x y → j ≤ v y) :
      (∑ x ∈ X, q.choose (u x)) ≤ ∑ y ∈ T, if j ≤ v y then q.choose (v y) else 0 := by
    have h := cut X hx (T.filter (fun y => ¬ j ≤ v y)) (filter_subset _ _) (by
      intro x px y py hr
      obtain ⟨yt,no⟩ := mem_filter.mp py
      exact no (inc x px y yt hr))
    rw [← sum_filter]
    exact Nat.le_of_add_le_add_right (h.trans_eq (sum_filter_add_sum_filter_not T
      (fun y => j ≤ v y) (fun y => q.choose (v y))).symm)
  apply kneser_overlap_tail_strict S T u v us vt
  · intro j
    rw [← sum_filter]
    refine tail _ (filter_subset _ _) j ?_
    intro x px y py hr
    obtain ⟨xs,le⟩ := mem_filter.mp px
    exact le.trans (rise x xs y py hr)
  obtain ⟨z,hz,strict⟩ := strict
  let j := u z + 1
  let X := S.filter fun x => j ≤ u x
  have fresh : z ∉ X := fun h => (Nat.lt_irrefl (u z)) (mem_filter.mp h).2
  have n := Nat.choose_pos (us z hz)
  refine ⟨j,Nat.succ_pos _,?_⟩
  rw [← sum_filter]
  apply lt_of_lt_of_le _ (tail (insert z X) (insert_subset hz (filter_subset _ _)) j ?_)
  · rw [sum_insert fresh]
    change (∑ x ∈ X, q.choose (u x)) < _
    omega
  intro x px y py hr
  rcases mem_insert.mp px with rfl|mem
  · exact strict y py hr
  obtain ⟨xs,le⟩ := mem_filter.mp mem
  exact le.trans (rise x xs y py hr)
