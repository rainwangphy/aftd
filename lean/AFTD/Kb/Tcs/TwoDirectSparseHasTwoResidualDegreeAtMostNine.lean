import AFTD.Prelude

/-!
# two_direct_sparse_has_two_residual_degree_at_most_nine

Topic: graphs   Node: c3a735173a2a

Provenance: helper lemma.

Any sparse two-direct-edge incidence system has at least two distinct centers of degree at most nine after leaves occurring in only one row are discarded.
-/

open Finset

theorem two_direct_sparse_has_two_residual_degree_at_most_nine_sum_card_eq
    {H L : Type} [DecidableEq H] [DecidableEq L]
    (C : Finset H) (N : H → Finset L) :
  ∑ i ∈ C, (N i).card = ∑ l ∈ C.biUnion N, (C.filter (fun i => l ∈ N i)).card := by
  have h1 : ∑ i ∈ C, (N i).card = ∑ i ∈ C, ∑ l ∈ C.biUnion N, (if l ∈ N i then 1 else 0) := by
    apply sum_congr rfl
    intro i hi
    rw [← sum_filter]
    have : (C.biUnion N).filter (fun l => l ∈ N i) = N i := by
      ext l
      simp only [mem_filter, mem_biUnion]
      constructor
      · intro h; exact h.2
      · intro hl; exact ⟨⟨i, hi, hl⟩, hl⟩
    rw [this, card_eq_sum_ones]
  rw [h1, sum_comm]
  apply sum_congr rfl
  intro l _hl
  rw [card_eq_sum_ones, sum_filter]

theorem two_direct_sparse_has_two_residual_degree_at_most_nine_sum_card_filter_eq
    {H L : Type} [DecidableEq H] [DecidableEq L]
    (C : Finset H) (N : H → Finset L) (P : L → Prop) [DecidablePred P] :
  ∑ v ∈ C, ((N v).filter P).card = ∑ l ∈ (C.biUnion N).filter P, (C.filter (fun i => l ∈ N i)).card := by
  have h1 : ∑ v ∈ C, ((N v).filter P).card = ∑ v ∈ C, ∑ l ∈ (C.biUnion N).filter P, (if l ∈ N v then 1 else 0) := by
    apply sum_congr rfl
    intro v hv
    rw [← sum_filter]
    have : ((C.biUnion N).filter P).filter (fun l => l ∈ N v) = (N v).filter P := by
      ext l
      simp only [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨-, hPl⟩, hlv⟩; exact ⟨hlv, hPl⟩
      · rintro ⟨hlv, hPl⟩; exact ⟨⟨⟨v, hv, hlv⟩, hPl⟩, hlv⟩
    rw [this, card_eq_sum_ones]
  rw [h1, sum_comm]
  apply sum_congr rfl
  intro l _hl
  rw [card_eq_sum_ones, sum_filter]

theorem two_direct_sparse_has_two_residual_degree_at_most_nine_sum_filter_card_le
    {H L : Type} [DecidableEq H] [DecidableEq L]
    (C : Finset H) (N : H → Finset L) :
    let P := fun l => 2 ≤ (C.filter (fun i => l ∈ N i)).card
    (∑ l ∈ (C.biUnion N).filter P, (C.filter (fun i => l ∈ N i)).card) + 2 * (C.biUnion N).card
      ≤ 2 * (∑ i ∈ C, (N i).card) := by
  intro P
  have h_sum := two_direct_sparse_has_two_residual_degree_at_most_nine_sum_card_eq C N
  have h_le : ∑ l ∈ C.biUnion N, ((if P l then (C.filter (fun i => l ∈ N i)).card else 0) + 2)
      ≤ ∑ l ∈ C.biUnion N, 2 * (C.filter (fun i => l ∈ N i)).card := by
    apply sum_le_sum
    intro l hl
    rw [mem_biUnion] at hl
    rcases hl with ⟨v, hvC, hvl⟩
    have hpos : 1 ≤ (C.filter (fun i => l ∈ N i)).card :=
      card_pos.mpr ⟨v, mem_filter.mpr ⟨hvC, hvl⟩⟩
    dsimp [P]
    split_ifs with h
    · omega
    · omega
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm, ← sum_filter, ← mul_sum, ← h_sum] at h_le
  exact h_le

lemma two_direct_sparse_has_two_residual_degree_at_most_nine_indicator_pair
    {H : Type} [DecidableEq H] (C : Finset H) (a b : H)
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
  ∑ v ∈ C, (if v = a ∨ v = b then 1 else 0) = 2 := by
  have : ∑ v ∈ C, (if v = a ∨ v = b then 1 else 0) =
      (C.filter (fun v => v = a ∨ v = b)).card := by
    rw [card_eq_sum_ones, sum_filter]
  rw [this]
  have h_eq : C.filter (fun v => v = a ∨ v = b) = {a, b} := by
    ext x
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · intro h; exact h.2
    · intro h
      rcases h with rfl | rfl
      · exact ⟨ha, Or.inl rfl⟩
      · exact ⟨hb, Or.inr rfl⟩
  rw [h_eq, card_pair hab]

theorem two_direct_sparse_has_two_residual_degree_at_most_nine {H L : Type} [DecidableEq H] [DecidableEq L] (C : Finset H) (N : H → Finset L) (a b c d : H) (ac : a ∈ C) (bc : b ∈ C) (cc : c ∈ C) (dc : d ∈ C) (ab : a ≠ b) (cd : c ≠ d) (many : 2 ≤ C.card) (budget : 3 * (∑ i ∈ C, (N i).card) + 14 < 3 * (C.biUnion N).card + 15 * (C.card - 1)) : let deg := fun v => ((N v).filter (fun l => 2 ≤ (C.filter (fun i => l ∈ N i)).card)).card + (if v = a ∨ v = b then 1 else 0) + (if v = c ∨ v = d then 1 else 0); ∃ v ∈ C, ∃ w ∈ C, v ≠ w ∧ deg v ≤ 9 ∧ deg w ≤ 9 := by
  intro deg
  by_contra h_not
  have hcard : (C.filter (fun v => deg v ≤ 9)).card ≤ 1 := by
    by_contra hc
    have ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp (show 1 < (C.filter (fun v => deg v ≤ 9)).card by omega)
    rw [Finset.mem_filter] at hv hw
    exact h_not ⟨v, hv.1, w, hw.1, hne, hv.2, hw.2⟩
  have hsplit : ∑ v ∈ C, deg v =
      (∑ v ∈ C with ¬ (deg v ≤ 9), deg v) + (∑ v ∈ C with deg v ≤ 9, deg v) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not C (fun v => deg v ≤ 9) deg).symm
  have h10 : 10 * (C.card - 1) ≤ ∑ v ∈ C, deg v := by
    have h1 : 10 * (C.filter (fun v => ¬ (deg v ≤ 9))).card ≤ ∑ v ∈ C with ¬ (deg v ≤ 9), deg v := by
      have : 10 * (C.filter (fun v => ¬ (deg v ≤ 9))).card = ∑ _v ∈ C.filter (fun v => ¬ (deg v ≤ 9)), 10 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [this]
      apply Finset.sum_le_sum
      intro v hv
      rw [Finset.mem_filter] at hv
      omega
    have hcard2 : C.card ≤ (C.filter (fun v => ¬ (deg v ≤ 9))).card + 1 := by
      have := Finset.card_filter_add_card_filter_not (s := C) (p := fun v => deg v ≤ 9)
      omega
    omega
  let P := fun l => 2 ≤ (C.filter (fun i => l ∈ N i)).card
  have h_deg_sum : ∑ v ∈ C, deg v =
      (∑ v ∈ C, ((N v).filter P).card) + 4 := by
    have h_split : ∑ v ∈ C, deg v =
        (∑ v ∈ C, ((N v).filter P).card) +
        (∑ v ∈ C, (if v = a ∨ v = b then 1 else 0)) +
        (∑ v ∈ C, (if v = c ∨ v = d then 1 else 0)) := by
      dsimp [deg, P]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    rw [h_split, two_direct_sparse_has_two_residual_degree_at_most_nine_indicator_pair C a b ac bc ab,
        two_direct_sparse_has_two_residual_degree_at_most_nine_indicator_pair C c d cc dc cd]
  have h_res : (∑ v ∈ C, ((N v).filter P).card) + 2 * (C.biUnion N).card ≤ 2 * (∑ i ∈ C, (N i).card) := by
    rw [two_direct_sparse_has_two_residual_degree_at_most_nine_sum_card_filter_eq]
    exact two_direct_sparse_has_two_residual_degree_at_most_nine_sum_filter_card_le C N
  omega
