import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapShiftHit

/-!
# kneser_overlap_shifted_traces

Topic: combinatorics   Node: 9520d54d7d45

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts in arXiv:2612.43430 §2, in particular Lemma 2.1, applied to the endpoint reduction for arXiv:2612.42004 Conjecture 4.

If 2k≤N+1, deleting the final point N from each member of a shifted intersecting k-uniform family on [0,N] leaves an intersecting family closed under all left shifts at each rank.
-/

open Finset in
lemma kneser_overlap_shifted_traces_erase_inter_range_eq {X : Finset ℕ} {N j : ℕ} (hj : j ≤ N) :
    (X.erase N) ∩ range j = X ∩ range j := by
  ext x
  simp only [mem_inter, mem_erase, mem_range]
  constructor
  · rintro ⟨⟨-, hxX⟩, hxj⟩
    exact ⟨hxX, hxj⟩
  · rintro ⟨hxX, hxj⟩
    refine ⟨⟨?_, hxX⟩, hxj⟩
    rintro rfl
    omega

open Finset in
lemma kneser_overlap_shifted_traces_insert_inter_range_eq {T : Finset ℕ} {N j : ℕ} (hj : j ≤ N) :
    (insert N T) ∩ range j = T ∩ range j := by
  ext x
  simp only [mem_inter, mem_insert, mem_range]
  constructor
  · rintro ⟨rfl | hxT, hxj⟩
    · omega
    · exact ⟨hxT, hxj⟩
  · rintro ⟨hxT, hxj⟩
    exact ⟨Or.inr hxT, hxj⟩

open Finset in
theorem kneser_overlap_shifted_traces {N k : ℕ} (hn : 2*k ≤ N+1)
    (A : Finset (Finset ℕ))
    (uniform : ∀ X ∈ A, X ⊆ range (N+1) ∧ X.card = k)
    (ai : ∀ X ∈ A, ∀ Y ∈ A, ¬Disjoint X Y)
    (shift : ∀ X ∈ A, ∀ T ⊆ range (N+1), T.card = X.card →
      (∀ j ≤ N+1, (X ∩ range j).card ≤ (T ∩ range j).card) → T ∈ A) :
    let R := A.image fun X => X.erase N
    (∀ U ∈ R, ∀ V ∈ R, ¬Disjoint U V) ∧
    (∀ U ∈ R, ∀ T ⊆ range N, T.card = U.card →
      (∀ j ≤ N, (U ∩ range j).card ≤ (T ∩ range j).card) → T ∈ R) := by
  intro R
  refine ⟨?_, ?_⟩
  · intro U hU V hV
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
    obtain ⟨Y, hY, rfl⟩ := mem_image.mp hV
    obtain ⟨t, htle, hthit⟩ :=
      kneser_overlap_shift_hit A (fun W hW => (uniform W hW).1) ai shift X hX Y hY
    have htN : t ≤ N := by
      by_contra! hgt
      have ht : t = N + 1 := by omega
      subst ht
      have hX_sub := (uniform X hX).1
      have hY_sub := (uniform Y hY).1
      have hX_card := (uniform X hX).2
      have hY_card := (uniform Y hY).2
      rw [inter_eq_left.mpr hX_sub, inter_eq_left.mpr hY_sub, hX_card, hY_card] at hthit
      omega
    rw [← kneser_overlap_shifted_traces_erase_inter_range_eq htN,
        ← kneser_overlap_shifted_traces_erase_inter_range_eq (X := Y) htN] at hthit
    intro hdisj
    have hd : Disjoint ((X.erase N) ∩ range t) ((Y.erase N) ∩ range t) :=
      disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left hdisj)
    have h_union : ((X.erase N) ∩ range t) ∪ ((Y.erase N) ∩ range t) ⊆ range t := by
      intro x hx
      cases mem_union.mp hx with
      | inl h => exact (mem_inter.mp h).2
      | inr h => exact (mem_inter.mp h).2
    have h_card := card_le_card h_union
    rw [card_union_of_disjoint hd, card_range] at h_card
    omega
  · intro U hU T hT hTcard hj
    obtain ⟨X, hX, rfl⟩ := mem_image.mp hU
    have hT_not_N : N ∉ T := by
      intro hN
      have := hT hN
      rw [mem_range] at this
      omega
    by_cases hNX : N ∈ X
    · let T' := insert N T
      have hT'card : T'.card = X.card := by
        have : 0 < X.card := card_pos.mpr ⟨N, hNX⟩
        rw [card_insert_of_notMem hT_not_N, hTcard, card_erase_of_mem hNX]
        omega
      have hT'sub : T' ⊆ range (N + 1) := by
        rw [insert_subset_iff]
        exact ⟨mem_range.mpr (Nat.lt_succ_self N), hT.trans (range_mono (Nat.le_succ N))⟩
      have hT'shift : ∀ j ≤ N + 1, (X ∩ range j).card ≤ (T' ∩ range j).card := by
        intro j hjle
        rcases Nat.lt_or_eq_of_le hjle with hjlt | rfl
        · have hjN : j ≤ N := Nat.le_of_lt_succ hjlt
          rw [← kneser_overlap_shifted_traces_erase_inter_range_eq hjN,
              kneser_overlap_shifted_traces_insert_inter_range_eq hjN]
          exact hj j hjN
        · rw [inter_eq_left.mpr (uniform X hX).1, inter_eq_left.mpr hT'sub, hT'card]
      have hT'A : T' ∈ A := shift X hX T' hT'sub hT'card hT'shift
      rw [mem_image]
      refine ⟨T', hT'A, erase_insert hT_not_N⟩
    · have hUX : X.erase N = X := erase_eq_of_notMem hNX
      have hTcard' : T.card = X.card := by rw [hTcard, hUX]
      have hTsub : T ⊆ range (N + 1) := hT.trans (range_mono (Nat.le_succ N))
      have hTshift : ∀ j ≤ N + 1, (X ∩ range j).card ≤ (T ∩ range j).card := by
        intro j hjle
        rcases Nat.lt_or_eq_of_le hjle with hjlt | rfl
        · have hjN : j ≤ N := Nat.le_of_lt_succ hjlt
          rw [← kneser_overlap_shifted_traces_erase_inter_range_eq hjN]
          exact hj j hjN
        · rw [inter_eq_left.mpr (uniform X hX).1, inter_eq_left.mpr hTsub, hTcard']
      have hTA : T ∈ A := shift X hX T hTsub hTcard' hTshift
      rw [mem_image]
      refine ⟨T, hTA, erase_eq_of_notMem hT_not_N⟩
