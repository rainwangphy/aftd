import AFTD.Prelude

/-!
# kneser_overlap_core_shift

Topic: combinatorics   Node: 51c787525e0d

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Balanced matching after shifting, complementary pairs on the final even block. Experiment 94778.

Put V equal to the interval of positions from s to N−1 and W equal to V without s. If a family of (k+1)-sets on the first N positions is right shifted in prefix-count order, then it contains each (k+1)-subset of V that contains the W-trace of one of its members.
-/

open Finset in
theorem kneser_overlap_core_shift (s : ℕ) {k N : ℕ}
    (X : Finset (Finset ℕ))
    (unif : ∀ A ∈ X, A ⊆ range N ∧ A.card = k+1)
    (shift : ∀ A ∈ X, ∀ B ⊆ range N, B.card = A.card →
      (∀ j ≤ N, (B ∩ range j).card ≤ (A ∩ range j).card) → B ∈ X) :
    let V := range N \ range s
    let W := V.erase s
    ∀ A ∈ X, ∀ B ⊆ V, B.card = k+1 → A ∩ W ⊆ B → B ∈ X := by
  intro V W A a B b sz tr
  obtain ⟨sub,c⟩ := unif A a
  refine shift A a B (Subset.trans b sdiff_subset) (sz.trans c.symm) ?_
  intro j hj
  by_cases h : j ≤ s
  · have e : B ∩ range j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hb,lt⟩ := mem_inter.mp hx
      exact (mem_sdiff.mp (b hb)).2 (range_mono h lt)
    simp [e]
  have small : A \ range j ⊆ B \ range j := by
    intro x hx
    obtain ⟨u,v⟩ := mem_sdiff.mp hx
    have l : s < x := lt_of_lt_of_le (Nat.lt_of_not_ge h)
      (Nat.le_of_not_gt (fun e => v (mem_range.mpr e)))
    exact mem_sdiff.mpr ⟨tr (mem_inter.mpr ⟨u,mem_erase.mpr ⟨l.ne',
      mem_sdiff.mpr ⟨sub u,fun e => l.not_ge (mem_range.mp e).le⟩⟩⟩),v⟩
  have le := card_le_card small
  have eq (T : Finset ℕ) : (T \ range j).card + (T ∩ range j).card = T.card := by
    have z : T \ range j = T \ (T ∩ range j) := by
      ext y
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [z]
    exact card_sdiff_add_card_eq_card inter_subset_left
  have e := eq A
  have f := eq B
  omega
