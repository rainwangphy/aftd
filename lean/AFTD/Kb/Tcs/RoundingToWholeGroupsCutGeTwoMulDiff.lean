import AFTD.Prelude

/-!
# rounding_to_whole_groups_cut_ge_two_mul_diff

Topic: graphs   Node: 5c61cf7631c3

Provenance: helper lemma. arXiv:2612.14509 Lemma 3

Let G be a finite simple graph whose vertex set is partitioned into m disjoint groups V_1, ..., V_m, each of size t, satisfying the cut expansion condition cut(X) >= 2 min(|X|, t - |X|) for all X ⊆ V_i in each group. For any natural number b with 1 <= b <= m, any set T of size bt, and any selection B of b groups having the largest intersections with T (meaning for all i in B and j not in B, |T ∩ V_j| <= |T ∩ V_i|), the total internal crossing edges across all groups between T and its complement is at least twice the number of vertices in (union_{i in B} V_i) \ T.
-/

private lemma rounding_to_whole_groups_cut_ge_two_mul_diff_card_biUnion_diff
    {V : Type*} [Fintype V] [DecidableEq V]
    {m t : ℕ} (V_groups : Fin m → Finset V)
    (h_disj : Pairwise fun i j => Disjoint (V_groups i) (V_groups j))
    (h_size : ∀ i, (V_groups i).card = t)
    (T : Finset V) (B : Finset (Fin m)) :
    ((B.biUnion V_groups) \ T).card = ∑ i ∈ B, (t - (T ∩ V_groups i).card) := by
  have h_eq : (B.biUnion V_groups) \ T = B.biUnion (fun i => V_groups i \ T) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_biUnion]
    tauto
  rw [h_eq]
  have h_pwd : (B : Set (Fin m)).PairwiseDisjoint (fun i => V_groups i \ T) := by
    intro i hi j hj hij
    exact (h_disj hij).mono Finset.sdiff_subset Finset.sdiff_subset
  rw [Finset.card_biUnion h_pwd]
  congr 1 with i
  rw [Finset.card_sdiff, h_size i]

private lemma rounding_to_whole_groups_cut_ge_two_mul_diff_card_T_eq_sum
    {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (V_groups : Fin m → Finset V)
    (h_disj : Pairwise fun i j => Disjoint (V_groups i) (V_groups j))
    (h_cover : Finset.univ.biUnion V_groups = Finset.univ)
    (T : Finset V) :
    T.card = ∑ i : Fin m, (T ∩ V_groups i).card := by
  have h_eq : T = Finset.univ.biUnion (fun i => T ∩ V_groups i) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
    constructor
    · intro hx
      have hx_univ : x ∈ (Finset.univ : Finset V) := Finset.mem_univ x
      rw [← h_cover] at hx_univ
      rcases Finset.mem_biUnion.mp hx_univ with ⟨i, -, hi⟩
      exact ⟨i, hx, hi⟩
    · rintro ⟨i, hx, -⟩
      exact hx
  conv_lhs => rw [h_eq]
  have h_pwd : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i => T ∩ V_groups i) := by
    intro i _ j _ hij
    exact (h_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [Finset.card_biUnion h_pwd]

private lemma rounding_to_whole_groups_cut_ge_two_mul_diff_sum_sdiff_eq_sum_compl
    {m t : ℕ} (x : Fin m → ℕ) (hx : ∀ i, x i ≤ t)
    (B : Finset (Fin m)) (b : ℕ) (hB : B.card = b)
    (hT : ∑ i : Fin m, x i = b * t) :
    ∑ i ∈ B, (t - x i) = ∑ j ∈ Bᶜ, x j := by
  have h1 : ∑ i ∈ B, (t - x i) = (∑ i ∈ B, t) - (∑ i ∈ B, x i) := by
    rw [← Finset.sum_tsub_distrib]
    intro i hi
    exact hx i
  rw [Finset.sum_const, smul_eq_mul, hB] at h1
  have h2 : ∑ i : Fin m, x i = (∑ i ∈ B, x i) + (∑ j ∈ Bᶜ, x j) := by
    exact (Finset.sum_add_sum_compl B x).symm
  rw [hT] at h2
  omega

private lemma rounding_to_whole_groups_cut_ge_two_mul_diff_sum_diff_le_sum_min
    {m t : ℕ} (x : Fin m → ℕ) (hx : ∀ i, x i ≤ t)
    (B : Finset (Fin m)) (b : ℕ) (hB : B.card = b)
    (hT : ∑ i : Fin m, x i = b * t)
    (hB_max : ∀ i ∈ B, ∀ j ∉ B, x j ≤ x i) :
    ∑ i ∈ B, (t - x i) ≤ ∑ i : Fin m, min (x i) (t - x i) := by
  have hsplit : ∑ i : Fin m, min (x i) (t - x i) =
      (∑ i ∈ B, min (x i) (t - x i)) + (∑ j ∈ Bᶜ, min (x j) (t - x j)) := by
    exact (Finset.sum_add_sum_compl B _).symm
  rw [hsplit]
  by_cases hcase : ∀ i ∈ B, t - x i ≤ x i
  · have hmin : ∀ i ∈ B, min (x i) (t - x i) = t - x i := by
      intro i hi
      exact min_eq_right (hcase i hi)
    have hsum : ∑ i ∈ B, min (x i) (t - x i) = ∑ i ∈ B, (t - x i) := by
      exact Finset.sum_congr rfl (fun i hi => hmin i hi)
    rw [hsum]
    exact Nat.le_add_right _ _
  · push Not at hcase
    rcases hcase with ⟨i0, hi0, hlt⟩
    have hj_le : ∀ j ∈ Bᶜ, x j ≤ t - x j := by
      intro j hj
      rw [Finset.mem_compl] at hj
      have hxj_le : x j ≤ x i0 := hB_max i0 hi0 j hj
      have hxi0 : x i0 ≤ t := hx i0
      omega
    have hmin : ∀ j ∈ Bᶜ, min (x j) (t - x j) = x j := by
      intro j hj
      exact min_eq_left (hj_le j hj)
    have hsum : ∑ j ∈ Bᶜ, min (x j) (t - x j) = ∑ j ∈ Bᶜ, x j := by
      exact Finset.sum_congr rfl (fun j hj => hmin j hj)
    rw [hsum, ← rounding_to_whole_groups_cut_ge_two_mul_diff_sum_sdiff_eq_sum_compl x hx B b hB hT]
    exact Nat.le_add_left _ _

/-- In a finite graph partitioned into groups of size t satisfying cut expansion, the crossing edges between selected and unselected vertices within groups is at least twice the added vertices. -/
theorem rounding_to_whole_groups_cut_ge_two_mul_diff
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {m t : ℕ} (V_groups : Fin m → Finset V)
    (h_disj : Pairwise fun i j => Disjoint (V_groups i) (V_groups j))
    (h_cover : Finset.univ.biUnion V_groups = Finset.univ)
    (h_size : ∀ i, (V_groups i).card = t)
    (h_exp : ∀ i, ∀ X ⊆ V_groups i,
      2 * min X.card (t - X.card) ≤ (G.interedges X (V_groups i \ X)).card)
    (b : ℕ) (hb : 1 ≤ b ∧ b ≤ m)
    (T : Finset V) (hT : T.card = b * t)
    (B : Finset (Fin m)) (hB : B.card = b)
    (hB_max : ∀ i ∈ B, ∀ j ∉ B, (T ∩ V_groups j).card ≤ (T ∩ V_groups i).card) :
    2 * ((B.biUnion V_groups) \ T).card ≤
      ∑ i : Fin m, (G.interedges (T ∩ V_groups i) (V_groups i \ T)).card := by
  let x : Fin m → ℕ := fun i => (T ∩ V_groups i).card
  have hx : ∀ i, x i ≤ t := by
    intro i
    have : T ∩ V_groups i ⊆ V_groups i := Finset.inter_subset_right
    have hcard := Finset.card_le_card this
    rw [h_size i] at hcard
    exact hcard
  have hT_sum : ∑ i : Fin m, x i = b * t := by
    have hsum := rounding_to_whole_groups_cut_ge_two_mul_diff_card_T_eq_sum V_groups h_disj h_cover T
    rw [← hT, hsum]
  have h_diff_eq : ((B.biUnion V_groups) \ T).card = ∑ i ∈ B, (t - x i) :=
    rounding_to_whole_groups_cut_ge_two_mul_diff_card_biUnion_diff V_groups h_disj h_size T B
  have h_le_min : ∑ i ∈ B, (t - x i) ≤ ∑ i : Fin m, min (x i) (t - x i) :=
    rounding_to_whole_groups_cut_ge_two_mul_diff_sum_diff_le_sum_min x hx B b hB hT_sum hB_max
  have h_mul_le : 2 * ((B.biUnion V_groups) \ T).card ≤ 2 * ∑ i : Fin m, min (x i) (t - x i) := by
    rw [h_diff_eq]
    exact Nat.mul_le_mul_left 2 h_le_min
  rw [Finset.mul_sum] at h_mul_le
  apply le_trans h_mul_le
  apply Finset.sum_le_sum
  intro i _
  have hX : T ∩ V_groups i ⊆ V_groups i := Finset.inter_subset_right
  have heq : V_groups i \ (T ∩ V_groups i) = V_groups i \ T := by
    ext z
    simp
  rw [← heq]
  exact h_exp i (T ∩ V_groups i) hX
