import AFTD.Prelude

/-!
# finite_card_le_of_unequal_rise_prefixes

Topic: combinatorics   Node: 54c12e3e69fd

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The cumulative height label is from the source.

If at every index of A the numbers of earlier indices of A and B differ, then the cardinality of A is at most that of B.
-/

theorem finite_card_le_of_unequal_rise_prefixes {N : ℕ} (A B : Finset (Fin N))
    (h : ∀ t ∈ A, (A.filter (fun i => i<t)).card ≠ (B.filter (fun i => i<t)).card) :
    A.card ≤ B.card := by
  classical
  let pre (L : Finset (Fin N)) (k : ℕ) := L.filter (fun i => i.val < k)
  have claim (k : ℕ) : k ≤ N → (pre A k).card ≤ (pre B k).card := by
    induction k with
    | zero => simp [pre]
    | succ k ih =>
      intro nk
      let t : Fin N := ⟨k,by omega⟩
      have le := ih (by omega)
      have mono : pre B k ⊆ pre B (k+1) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, by have := (Finset.mem_filter.mp hi).2; omega⟩
      have mb := Finset.card_le_card mono
      by_cases atMem : t ∈ A
      · have ne := h t atMem
        change (pre A k).card ≠ (pre B k).card at ne
        have inc : pre A (k+1) ⊆ insert t (pre A k) := by
          intro i hi
          obtain ⟨ia,lt⟩ := Finset.mem_filter.mp hi
          by_cases eq : i=t
          · exact Finset.mem_insert.mpr (Or.inl eq)
          · have vne : i.val ≠ k := fun e => eq (Fin.ext e)
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ia,by omega⟩)
        have b1 := Finset.card_le_card inc
        have b2 := Finset.card_insert_le t (pre A k)
        omega
      · have inc : pre A (k+1) ⊆ pre A k := by
          intro i hi
          obtain ⟨ia,lt⟩ := Finset.mem_filter.mp hi
          have vne : i.val ≠ k := by intro e; exact atMem ((Fin.ext e : i=t) ▸ ia)
          exact Finset.mem_filter.mpr ⟨ia,by omega⟩
        exact (Finset.card_le_card inc).trans (le.trans mb)
  have full (L : Finset (Fin N)) : pre L N = L := Finset.filter_true_of_mem (fun i _ => i.isLt)
  simpa only [full] using claim N le_rfl
