import AFTD.Prelude
import AFTD.Kb.Tcs.CircularSplitSides
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# circular_split_sides_card

Topic: combinatorics   Node: ad2ac901d04f

Provenance: formalization of a published result. Source: arXiv:2612.01710, Section 1

For any n ≥ 1, the number of split sides in the circular split system on n labels (including the empty split) is exactly 1 + n choose 2.
-/

/-- The circular split system on n labels has cardinality 1 + C(n,2). -/
theorem circular_split_sides_card (n : ℕ) (hn : 1 ≤ n) : (circular_split_sides n).card = 1 + n.choose 2 := by
  have hcardS : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card = n.choose 2 := by
    have hoff : (Finset.univ : Finset (Fin n)).offDiag = (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) := by
      ext p
      simp [Finset.mem_offDiag, Finset.mem_filter]
    have hdisj : Disjoint ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2))
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact absurd h2 (not_lt.mpr (le_of_lt h1))
    have hswap : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)).card
        = ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p _ q _ he
        simp only [Prod.mk.injEq] at he
        exact Prod.ext he.2 he.1
      · intro b hb
        refine ⟨(b.2, b.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa using hb
        · simp
    have hsplit : (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
        = ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2))
          ∪ ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2 < p.1)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_iff_lt_or_gt]
    have h1 : (Finset.univ : Finset (Fin n)).offDiag.card = n * n - n := by
      rw [Finset.offDiag_card]
      simp
    rw [hoff, hsplit, Finset.card_union_of_disjoint hdisj, hswap] at h1
    rw [Nat.choose_two_right]
    have hmul : n * (n - 1) = n * n - n := by
      simpa using Nat.mul_pred n n
    have h2 : n * (n - 1) = 2 * ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card := by
      rw [hmul, ← h1]
      ring
    rw [h2]
    exact (Nat.mul_div_cancel_left _ (n := 2) (by norm_num)).symm
  have hcardA : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => 0 < p.1.val ∧ p.1 ≤ p.2)).card
      = ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card := by
    refine Finset.card_bij (fun (p : Fin n × Fin n) _ => (⟨p.1.val - 1, ?_⟩, p.2)) ?_ ?_ ?_
    · have := p.1.isLt; omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      show p.1.val - 1 < p.2.val
      omega
    · intro p hp q hq he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      simp only [Prod.mk.injEq, Fin.mk.injEq] at he
      have hpq1 : p.1 = q.1 := by
        apply Fin.ext
        show p.1.val = q.1.val
        omega
      exact Prod.ext hpq1 he.2
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      have hbnd : b.1.val + 1 < n := by have := b.1.isLt; have := b.2.isLt; omega
      have hmem : (⟨b.1.val + 1, hbnd⟩, b.2) ∈ (Finset.univ.filter (fun p : Fin n × Fin n => 0 < p.1.val ∧ p.1 ≤ p.2)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Nat.succ_pos _, hb⟩
      refine ⟨(⟨b.1.val + 1, hbnd⟩, b.2), hmem, ?_⟩
      apply Prod.ext
      · apply Fin.ext
        simp
      · rfl
  simp only [circular_split_sides]
  have hempty : ∅ ∉ (Finset.univ.filter (fun p : Fin n × Fin n => 0 < p.1.val ∧ p.1 ≤ p.2)).image (fun p => Finset.Icc p.1 p.2) := by
    intro h
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h
    obtain ⟨p, ⟨-, hp2⟩, hp⟩ := h
    have hm : p.1 ∈ Finset.Icc p.1 p.2 := Finset.mem_Icc.2 ⟨le_rfl, hp2⟩
    rw [hp] at hm
    simp at hm
  have hinj : Set.InjOn (fun p : Fin n × Fin n => Finset.Icc p.1 p.2)
      ↑(Finset.univ.filter (fun p : Fin n × Fin n => 0 < p.1.val ∧ p.1 ≤ p.2)) := by
    intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    have hpq' : Finset.Icc p.1 p.2 = Finset.Icc q.1 q.2 := hpq
    have h1 : p.1 = q.1 := by
      refine le_antisymm ?_ ?_
      · have hmem : q.1 ∈ Finset.Icc p.1 p.2 := by rw [hpq']; exact Finset.mem_Icc.2 ⟨le_rfl, hq.2⟩
        exact (Finset.mem_Icc.1 hmem).1
      · have hmem : p.1 ∈ Finset.Icc q.1 q.2 := by rw [← hpq']; exact Finset.mem_Icc.2 ⟨le_rfl, hp.2⟩
        exact (Finset.mem_Icc.1 hmem).1
    have h2 : p.2 = q.2 := by
      refine le_antisymm ?_ ?_
      · have hm0 : p.2 ∈ Finset.Icc p.1 p.2 := Finset.mem_Icc.2 ⟨hp.2, le_rfl⟩
        rw [hpq'] at hm0
        exact (Finset.mem_Icc.1 hm0).2
      · have hm0 : q.2 ∈ Finset.Icc q.1 q.2 := Finset.mem_Icc.2 ⟨hq.2, le_rfl⟩
        rw [← hpq'] at hm0
        exact (Finset.mem_Icc.1 hm0).2
    exact Prod.ext h1 h2
  rw [Finset.card_insert_of_notMem hempty, Finset.card_image_of_injOn hinj, hcardA, hcardS]
  omega
