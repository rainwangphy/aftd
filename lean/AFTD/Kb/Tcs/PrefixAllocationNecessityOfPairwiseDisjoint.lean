import AFTD.Prelude

/-!
# prefix_allocation_necessity_of_pairwise_disjoint

Topic: combinatorics   Node: c9eab697469a

Provenance: helper lemma. arXiv:2612.27190, Lemma 2.1

If E_0, ..., E_{t-1} are pairwise disjoint finite subsets of Fin n, then for every x in Nat, the sum over all i in Fin t of the number of elements in E_i with value strictly less than x is at most x.
-/

/-- Pairwise disjoint sets satisfy the prefix count sum inequality for every prefix threshold. -/
theorem prefix_allocation_necessity_of_pairwise_disjoint
    {n t : ℕ} (E : Fin t → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (E i) (E j)))
    (x : ℕ) :
    ∑ i : Fin t, (E i |>.filter (fun v => v.val < x)).card ≤ x := by
  have h_disj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint (fun i => (E i).filter (fun v => v.val < x)) := by
    intro i _ j _ hij
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hij)
  have h_sum := (Finset.card_biUnion h_disj).symm
  rw [h_sum]
  have h_sub : (Finset.univ.biUnion fun i => (E i).filter (fun v => v.val < x)) ⊆ Finset.univ.filter (fun (v : Fin n) => v.val < x) := by
    intro v hv
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hv ⊢
    rcases hv with ⟨i, _, hlt⟩
    exact hlt
  have h_card := Finset.card_le_card h_sub
  rw [Fin.card_filter_val_lt] at h_card
  exact h_card.trans (min_le_right n x)
