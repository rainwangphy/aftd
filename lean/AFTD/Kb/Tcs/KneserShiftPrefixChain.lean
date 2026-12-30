import AFTD.Prelude

/-!
# kneser_shift_prefix_chain

Topic: combinatorics   Node: 2ec04fbb966a

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts for two intersecting families, arXiv:2612.43430, and the prefix-count order.

A property closed under left shifts on the first N positions is closed under increasing all prefix counts at fixed cardinality on this ground set.
-/

open Finset in
theorem kneser_shift_prefix_chain {N : ℕ} (P : Finset ℕ → Prop)
    (step : ∀ i j : ℕ, i < j → j < N → ∀ S : Finset ℕ, i ∉ S → j ∈ S →
      P S → P (insert i (S.erase j))) :
    ∀ X T : Finset ℕ, X ⊆ range N → T ⊆ range N → T.card = X.card →
      (∀ j ≤ N, (X ∩ range j).card ≤ (T ∩ range j).card) → P X → P T := by
  intro X T hX hT he hpre hP
  suffices go : ∀ n : ℕ, ∀ S : Finset ℕ, (S \ T).card ≤ n → S ⊆ range N →
      T.card = S.card → (∀ j ≤ N, (S ∩ range j).card ≤ (T ∩ range j).card) →
      P S → P T by
    exact go _ X le_rfl hX he hpre hP
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn hS hcard hprefix hPS
    by_cases h : S ⊆ T
    · exact (eq_of_subset_of_card_le h hcard.le) ▸ hPS
    obtain ⟨z, hz, hzt⟩ := Finset.not_subset.mp h
    have hne : (S \ T).Nonempty := ⟨z, mem_sdiff.mpr ⟨hz, hzt⟩⟩
    let j := (S \ T).min' hne
    have hj : j ∈ S \ T := min'_mem _ hne
    obtain ⟨hjS, hjT⟩ := mem_sdiff.mp hj
    have jN : j < N := mem_range.mp (hS hjS)
    have ex : ∃ i, i ∈ T ∧ i ∉ S ∧ i < j := by
      by_contra bad
      have hsub : T ∩ range (j+1) ⊆ S ∩ range (j+1) := by
        intro x hx
        obtain ⟨hxt, hxj⟩ := mem_inter.mp hx
        refine mem_inter.mpr ⟨?_, hxj⟩
        by_contra hxS
        have hlt : x < j := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hxj))
          (fun heq => hjT (heq ▸ hxt))
        exact bad ⟨x, hxt, hxS, hlt⟩
      have heq := eq_of_subset_of_card_le hsub (hprefix (j+1) jN)
      have hm : j ∈ T ∩ range (j+1) := by
        rw [heq]
        exact mem_inter.mpr ⟨hjS, mem_range.mpr (Nat.lt_succ_self j)⟩
      exact hjT (mem_inter.mp hm).1
    obtain ⟨i, hiT, hiS, hij⟩ := ex
    let V := insert i (S.erase j)
    have subV : V ⊆ range N := by
      intro x hx
      rcases mem_insert.mp hx with hxi | hxe
      · exact hT (hxi.symm ▸ hiT)
      · exact hS (mem_erase.mp hxe).2
    have cardV : T.card = V.card := by
      have ni : i ∉ S.erase j := fun hi => hiS (mem_erase.mp hi).2
      have hc : 0 < S.card := card_pos.mpr ⟨j, hjS⟩
      unfold V
      rw [card_insert_of_notMem ni, card_erase_of_mem hjS]
      omega
    have lt : (V \ T).card < n := by
      have hn' : 0 < (S \ T).card := card_pos.mpr hne
      unfold V
      rw [insert_sdiff_of_mem _ hiT, erase_sdiff_comm, card_erase_of_mem hj]
      omega
    have pv : ∀ r ≤ N, (V ∩ range r).card ≤ (T ∩ range r).card := by
      intro r hr
      by_cases rj : j < r
      · have hjr : j ∈ S ∩ range r := mem_inter.mpr ⟨hjS, mem_range.mpr rj⟩
        have hir : i ∈ range r := mem_range.mpr (hij.trans rj)
        have hi : i ∉ (S ∩ range r).erase j :=
          fun h => hiS (mem_inter.mp (mem_erase.mp h).2).1
        have hc : 0 < (S ∩ range r).card := card_pos.mpr ⟨j, hjr⟩
        have hp := hprefix r hr
        unfold V
        rw [insert_inter_of_mem hir, erase_inter, card_insert_of_notMem hi, card_erase_of_mem hjr]
        omega
      · apply card_le_card
        intro x hx
        obtain ⟨hxV, hxr⟩ := mem_inter.mp hx
        refine mem_inter.mpr ⟨?_, hxr⟩
        rcases mem_insert.mp hxV with hxi | hxe
        · exact hxi.symm ▸ hiT
        by_contra ht
        have lo : j ≤ x := min'_le (S \ T) x (mem_sdiff.mpr ⟨(mem_erase.mp hxe).2, ht⟩)
        exact rj (lt_of_le_of_lt lo (mem_range.mp hxr))
    exact ih _ lt V le_rfl subV cardV pv (step i j hij jN S hiS hjS hPS)
