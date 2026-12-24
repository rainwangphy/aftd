import AFTD.Prelude

/-!
# mms_fork_cross_bound

Topic: fair_division   Node: 2b9ba3feff5f

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms. Refinement of the bound in MmsTrio.fork for the two projected failure counts. See experiments 76408 and 76412.

Consider a finite bipartite graph on sets A and B. Each vertex of A points to at most one vertex of B. Whenever two edges have no common endpoint, the first endpoint in one points to the second endpoint of the other in at least one direction. The edge count is at most 2 times the size of A plus the size of B.
-/

theorem mms_fork_cross_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (E : Finset (α × β)) (f : α → β → Prop)
    (sub : E ⊆ A ×ˢ B) (uniq : ∀ i j l, f i j → f i l → j = l)
    (cross : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 ∨ p.2 = q.2 ∨ f p.1 q.2 ∨ f q.1 p.2) :
    E.card ≤ 2*A.card+B.card := by
  classical
  by_cases hall : ∀ i ∈ A, (E.filter (fun p => p.1 = i)).card ≤ 2
  · have hmap : (E : Set (α × β)).MapsTo Prod.fst (A : Set α) := by
      intro p hp
      exact (Finset.mem_product.mp (sub hp)).1
    calc
      E.card = ∑ i ∈ A, (E.filter (fun p => p.1 = i)).card := by
        simpa using (Finset.card_eq_sum_card_fiberwise (s := E) (t := A) (f := Prod.fst) hmap)
      _ ≤ ∑ i ∈ A, 2 := Finset.sum_le_sum (by intro i hi; exact hall i hi)
      _ = A.card * 2 := by simp
      _ ≤ 2 * A.card + B.card := by omega
  · push_neg at hall
    obtain ⟨i, hiA, hdegnot⟩ := hall
    have hdeg : 3 ≤ (E.filter (fun p => p.1 = i)).card := by omega
    let rowI := E.filter (fun p => p.1 = i)
    have hdegI : 3 ≤ rowI.card := by simpa [rowI] using hdeg
    have rowI_le_B : rowI.card ≤ B.card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · intro p hp
        have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
        exact (Finset.mem_product.mp (sub hpE)).2
      · intro p hp q hq hpq
        have hp1 : p.1 = i := (Finset.mem_filter.mp hp).2
        have hq1 : q.1 = i := (Finset.mem_filter.mp hq).2
        exact Prod.ext (hp1.trans hq1.symm) hpq
    have hrow_other : ∀ u ∈ A, u ≠ i → (E.filter (fun p => p.1 = u)).card ≤ 1 := by
      intro u huA hui
      rw [Finset.card_le_one]
      intro p hp q hq
      have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
      have hp1 : p.1 = u := (Finset.mem_filter.mp hp).2
      have hqE : q ∈ E := (Finset.mem_filter.mp hq).1
      have hq1 : q.1 = u := (Finset.mem_filter.mp hq).2
      have hfi : ∀ v, (u, v) ∈ E → f i v := by
        intro v huvE
        let bad := rowI.filter (fun r => r.2 = v ∨ f u r.2)
        have hbad1 : (rowI.filter (fun r => r.2 = v)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro r hr s hs
          have hrE : r ∈ rowI := (Finset.mem_filter.mp hr).1
          have hsE : s ∈ rowI := (Finset.mem_filter.mp hs).1
          have hr1 : r.1 = i := (Finset.mem_filter.mp hrE).2
          have hs1 : s.1 = i := (Finset.mem_filter.mp hsE).2
          have hr2 : r.2 = v := (Finset.mem_filter.mp hr).2
          have hs2 : s.2 = v := (Finset.mem_filter.mp hs).2
          exact Prod.ext (hr1.trans hs1.symm) (hr2.trans hs2.symm)
        have hbad2 : (rowI.filter (fun r => f u r.2)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro r hr s hs
          have hrE : r ∈ rowI := (Finset.mem_filter.mp hr).1
          have hsE : s ∈ rowI := (Finset.mem_filter.mp hs).1
          have hr1 : r.1 = i := (Finset.mem_filter.mp hrE).2
          have hs1 : s.1 = i := (Finset.mem_filter.mp hsE).2
          have hrf : f u r.2 := (Finset.mem_filter.mp hr).2
          have hsf : f u s.2 := (Finset.mem_filter.mp hs).2
          have h2 : r.2 = s.2 := uniq u r.2 s.2 hrf hsf
          exact Prod.ext (hr1.trans hs1.symm) h2
        have hbad_sub : bad ⊆ rowI.filter (fun r => r.2 = v) ∪ rowI.filter (fun r => f u r.2) := by
          intro r hr
          simp only [bad, Finset.mem_filter, Finset.mem_union] at hr ⊢
          rcases hr with ⟨hrI, hor⟩
          rcases hor with hv | hf
          · exact Or.inl ⟨hrI, hv⟩
          · exact Or.inr ⟨hrI, hf⟩
        have hbad_le : bad.card ≤ 2 := by
          calc
            bad.card ≤ (rowI.filter (fun r => r.2 = v) ∪ rowI.filter (fun r => f u r.2)).card := Finset.card_le_card hbad_sub
            _ ≤ (rowI.filter (fun r => r.2 = v)).card + (rowI.filter (fun r => f u r.2)).card := Finset.card_union_le _ _
            _ ≤ 1 + 1 := add_le_add hbad1 hbad2
            _ = 2 := by norm_num
        have hnotsub : ¬ rowI ⊆ bad := by
          intro hsub
          have hcard := Finset.card_le_card hsub
          omega
        rw [Finset.not_subset] at hnotsub
        obtain ⟨r, hrI, hrbad⟩ := hnotsub
        have hrE : r ∈ E := (Finset.mem_filter.mp hrI).1
        have hr1 : r.1 = i := (Finset.mem_filter.mp hrI).2
        have hr2ne : r.2 ≠ v := by
          intro h
          apply hrbad
          simp [bad, hrI, h]
        have hru_notf : ¬ f u r.2 := by
          intro h
          apply hrbad
          simp [bad, hrI, h]
        have hc := cross r hrE (u, v) huvE
        rw [hr1] at hc
        rcases hc with h | h | h | h
        · exact (hui h.symm).elim
        · exact (hr2ne h).elim
        · exact h
        · exact (hru_notf h).elim
      have hup : (u, p.2) = p := Prod.ext hp1.symm rfl
      have huq : (u, q.2) = q := Prod.ext hq1.symm rfl
      have hfp : f i p.2 := hfi p.2 (by rw [hup]; exact hpE)
      have hfq : f i q.2 := hfi q.2 (by rw [huq]; exact hqE)
      have h2 : p.2 = q.2 := uniq i p.2 q.2 hfp hfq
      exact Prod.ext (hp1.trans hq1.symm) h2
    let S := E.filter (fun p => p.1 ≠ i)
    have hS_le : S.card ≤ (A.erase i).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro p hp
        have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
        have hne : p.1 ≠ i := (Finset.mem_filter.mp hp).2
        have hpA : p.1 ∈ A := (Finset.mem_product.mp (sub hpE)).1
        exact Finset.mem_erase.mpr ⟨hne, hpA⟩
      · intro p hp q hq hpq
        have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
        have hpne : p.1 ≠ i := (Finset.mem_filter.mp hp).2
        have hqE : q ∈ E := (Finset.mem_filter.mp hq).1
        have hpA : p.1 ∈ A := (Finset.mem_product.mp (sub hpE)).1
        have hrow := hrow_other p.1 hpA hpne
        rw [Finset.card_le_one] at hrow
        have hp_row : p ∈ E.filter (fun z => z.1 = p.1) := by simp [hpE]
        have hq_row : q ∈ E.filter (fun z => z.1 = p.1) := by simp [hqE, hpq]
        exact hrow p hp_row q hq_row
    have hSle : S.card ≤ A.card - 1 := by
      calc
        S.card ≤ (A.erase i).card := hS_le
        _ = A.card - 1 := Finset.card_erase_of_mem hiA
    calc
      E.card = rowI.card + S.card := by
        exact (Finset.card_filter_add_card_filter_not (s := E) (p := fun p : α × β => p.1 = i)).symm
      _ ≤ B.card + (A.card - 1) := add_le_add rowI_le_B hSle
      _ ≤ 2*A.card+B.card := by
        have hApos : 0 < A.card := Finset.card_pos.mpr ⟨i, hiA⟩
        omega
