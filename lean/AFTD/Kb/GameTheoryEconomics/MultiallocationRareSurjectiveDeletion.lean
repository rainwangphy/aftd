import AFTD.Prelude

/-!
# multiallocation_rare_surjective_deletion

Topic: fair_division   Node: 4a13f09cf515

Provenance: helper lemma. Helper for the demand-only lower bound for OP-4269, arXiv:2612.35816 §2 and Theorem 3.

For any family of k assignments of n+1 items to n agents there is an item e for which at most 2k/(n+1) assignments still cover every agent after deleting e. In integer form, n+1 times the number of those assignments is at most 2k.
-/

open Finset in
theorem multiallocation_rare_surjective_deletion (n k : ℕ)
    (a : Fin k → Fin (n+1) → Fin n) :
    ∃ e : Fin (n+1), (n+1) *
      (univ.filter (fun r => ∀ i : Fin n, ∃ j, j ≠ e ∧ a r j = i)).card ≤ 2*k := by
  let good := fun (e : Fin (n+1)) (r : Fin k) => ∀ i : Fin n, ∃ j, j ≠ e ∧ a r j = i
  have bound (r : Fin k) : (univ.filter fun e => good e r).card ≤ 2 := by
    obtain ⟨x,y,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (a r) (by simp)
    have sub : (univ.filter fun e => good e r) ⊆ ({x,y} : Finset (Fin (n+1))) := by
      intro e he
      by_contra h
      simp only [mem_insert, mem_singleton, not_or] at h
      have hs : Set.SurjOn (a r) (↑(univ.erase e)) (↑(univ : Finset (Fin n))) := by
        intro i _
        obtain ⟨j,hj,hi⟩ := (mem_filter.mp he).2 i
        exact ⟨j,mem_erase.mpr ⟨hj,mem_univ _⟩,hi⟩
      have inj := injOn_of_surjOn_of_card_le (a r)
        (fun i _ => mem_univ _) hs (by simp [card_erase_of_mem])
      exact hne (inj (mem_erase.mpr ⟨Ne.symm h.1,mem_univ _⟩)
        (mem_erase.mpr ⟨Ne.symm h.2,mem_univ _⟩) heq)
    exact (card_le_card sub).trans (by simp [hne])
  have total : (∑ e, (univ.filter (good e)).card) ≤ 2*k := by
    calc
      _ = ∑ e, ∑ r, if good e r then 1 else 0 := by simp [sum_boole]
      _ = ∑ r, ∑ e, if good e r then 1 else 0 := sum_comm
      _ = ∑ r, (univ.filter (fun e => good e r)).card := by simp [sum_boole]
      _ ≤ ∑ _ : Fin k, 2 := sum_le_sum (fun r _ => bound r)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨e,_,he⟩ := exists_min_image (univ : Finset (Fin (n+1)))
    (fun e => (univ.filter (good e)).card) univ_nonempty
  refine ⟨e,le_trans ?_ total⟩
  have h := sum_le_sum he
  simpa [good] using h
