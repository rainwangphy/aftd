import AFTD.Prelude

/-!
# mms_seventh_price_potential

Topic: fair_division   Node: 160e6d680116

Provenance: helper lemma. OP-4106, IN-2882. Second allocation lemma for the class price argument. See state/campaigns/subadditive_one_seventh_mms/layers.md.

Each request i has positive weight a_i and pairwise disjoint candidate classes D. In each candidate it has a threshold d_i(D) and nonnegative item prices with total at most one on D. If a_i (1 + Σ_D d_i(D)) exceeds the total request weight for each i, give each request a subset of one candidate whose omitted price is strictly below its threshold, disjointly across requests.
-/

set_option maxHeartbeats 1000000

theorem mms_seventh_price_potential {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (C : ι → Finset (Finset α)) (a : ι → ℝ) (d : ι → Finset α → ℝ)
    (w : ι → Finset α → α → ℝ) (dis : ∀ i, Set.PairwiseDisjoint (↑(C i) : Set (Finset α)) id)
    (pos : ∀ i, 0 < a i) (nn : ∀ i D, D ∈ C i → ∀ x, 0 ≤ w i D x)
    (cap : ∀ i D, D ∈ C i → (∑ x ∈ D, w i D x) ≤ 1)
    (enough : ∀ i, (∑ j, a j) < a i * ((∑ D ∈ C i, d i D) + 1)) :
    ∃ A : ι → Finset α, (Pairwise fun i j => Disjoint (A i) (A j)) ∧
      ∀ i, ∃ D ∈ C i, A i ⊆ D ∧ (∑ x ∈ D \ A i, w i D x) < d i D := open Finset in by
  classical
  have exists_class (i : ι) : (C i).Nonempty := by
    by_contra he
    have h := enough i
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty, zero_add, mul_one] at h
    exact h.not_ge (single_le_sum (f := a) (fun j _ => (pos j).le) (mem_univ i))
  choose D₀ hD₀ using exists_class
  let T := (ι → Finset α) × (ι → Finset α)
  let feasible : Finset T := univ.filter fun p =>
    (∀ i, p.1 i ∈ C i ∧ p.2 i ⊆ p.1 i) ∧ Pairwise fun i j => Disjoint (p.2 i) (p.2 j)
  let u (i : ι) (D A : Finset α) :=
    a i * (d i D - ∑ x ∈ D, w i D x + ∑ x ∈ A, w i D x)
  let F (p : T) := ∑ i, u i (p.1 i) (p.2 i)
  have start : feasible.Nonempty :=
    ⟨(D₀,fun _ => ∅), mem_filter.mpr ⟨mem_univ _, fun i => ⟨hD₀ i, empty_subset _⟩,
      fun _ _ _ => disjoint_empty_left _⟩⟩
  obtain ⟨⟨D,A⟩,good,optimal⟩ := exists_max_image feasible F start
  obtain ⟨valid,sep⟩ := (mem_filter.mp good).2
  change ∀ i, D i ∈ C i ∧ A i ⊆ D i at valid
  change Pairwise fun i j => Disjoint (A i) (A j) at sep
  refine ⟨A,sep,fun i => ⟨D i,(valid i).1,(valid i).2,?_⟩⟩
  by_contra! bad
  have nonpos : u i (D i) (A i) ≤ 0 := by
    rw [sum_sdiff_eq_sub (valid i).2] at bad
    exact mul_nonpos_of_nonneg_of_nonpos (pos i).le (by linarith only [bad])
  let loss (B : Finset α) (j : ι) := a j * ∑ x ∈ A j ∩ B, w j (D j) x
  have swap (B : Finset α) (hB : B ∈ C i) :
      a i * d i B ≤ ∑ j ∈ univ.erase i, loss B j := by
    let D' := Function.update D i B
    let A' := Function.update (fun j => A j \ B) i B
    have good' : (D',A') ∈ feasible := by
      refine mem_filter.mpr ⟨mem_univ _,fun j => ?_,fun j k ne => ?_⟩
      · change D' j ∈ C j ∧ A' j ⊆ D' j
        by_cases e : j = i
        · subst j
          simp [D',A',hB]
        simp only [D',A',Function.update_of_ne e]
        exact ⟨(valid j).1,sdiff_subset.trans (valid j).2⟩
      · change Disjoint (A' j) (A' k)
        by_cases e : j = i
        · subst j
          simp only [A',Function.update_self,Function.update_of_ne ne.symm]
          exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 hx
        by_cases g : k = i
        · subst k
          simp only [A',Function.update_self,Function.update_of_ne e]
          exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2 hy
        simp only [A',Function.update_of_ne e,Function.update_of_ne g]
        exact (sep ne).mono sdiff_subset sdiff_subset
    have top := optimal (D',A') good'
    change ∑ j, u j (D' j) (A' j) ≤ ∑ j, u j (D j) (A j) at top
    have one : u i (D' i) (A' i) = a i * d i B := by simp [u,D',A']
    have rest : ∑ j ∈ univ.erase i, u j (D' j) (A' j) =
        ∑ j ∈ univ.erase i, (u j (D j) (A j) - loss B j) := by
      refine sum_congr rfl fun j hj => ?_
      simp only [D',A',Function.update_of_ne (ne_of_mem_erase hj),u,loss]
      rw [← sub_eq_of_eq_add' (sum_inter_add_sum_sdiff (A j) B (w j (D j))).symm]
      ring
    rw [← add_sum_erase _ _ (mem_univ i),
        ← add_sum_erase univ (fun j => u j (D j) (A j)) (mem_univ i),one,rest,
        sum_sub_distrib] at top
    linarith only [top,nonpos]
  have total (j : ι) : ∑ B ∈ C i, loss B j ≤ a j := by
    unfold loss
    rw [← mul_sum]
    refine mul_le_of_le_one_right (pos j).le ?_
    have pair : Set.PairwiseDisjoint (↑(C i) : Set (Finset α)) fun B => A j ∩ B :=
      fun B hB E hE ne => (dis i hB hE ne).mono inter_subset_right inter_subset_right
    rw [← sum_biUnion pair]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_
      (fun x _ _ => nn j _ (valid j).1 x)) (cap j _ (valid j).1)
    intro x hx
    obtain ⟨B,_,hb⟩ := mem_biUnion.mp hx
    exact (valid j).2 (mem_inter.mp hb).1
  have cost := sum_le_sum swap
  rw [← mul_sum, sum_comm] at cost
  have low := cost.trans (sum_le_sum fun j _ => total j)
  have high := enough i
  rw [← add_sum_erase _ _ (mem_univ i)] at high
  linarith only [low,high]
