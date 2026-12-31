import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedOnlineSortingPolicy
import AFTD.Kb.Tcs.RandomOrderExpectedCost
import AFTD.Kb.Tcs.OptSortingCost
import AFTD.Kb.Tcs.OnlineSortingCost
import AFTD.Kb.Tcs.ArrayValues
import AFTD.Kb.Tcs.ListSortingCost

/-!
# random_order_online_sorting_ratio_ge_one

Topic: online_algorithms   Node: 3cf051d0f4c9

Provenance: formalization of a published result. Source: arXiv:2607.17289, Obs 2.2(iv)

For any n > 0, m ≥ n, policy R : RandomizedOnlineSortingPolicy n m, and input x : Fin n → ℝ, the expected cost under random order random_order_expected_cost R x is at least opt_sorting_cost x.
-/

lemma random_order_online_sorting_ratio_ge_one_cost_cons_cons (x y : ℝ) (ys : List ℝ) :
    list_sorting_cost (x :: y :: ys) = |x - y| + list_sorting_cost (y :: ys) := rfl

lemma random_order_online_sorting_ratio_ge_one_cost_nonneg (l : List ℝ) : 0 ≤ list_sorting_cost l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [random_order_online_sorting_ratio_ge_one_cost_cons_cons]
      have : 0 ≤ |x - y| := abs_nonneg (x - y)
      linarith

lemma random_order_online_sorting_ratio_ge_one_abs_sub_head_le (x : ℝ) (xs : List ℝ) (z : ℝ) (hz : z ∈ x :: xs) :
    |x - z| ≤ list_sorting_cost (x :: xs) := by
  induction xs generalizing x with
  | nil =>
    have : z = x := List.mem_singleton.mp hz
    rw [this, sub_self, abs_zero]
    rfl
  | cons y ys ih =>
    rw [random_order_online_sorting_ratio_ge_one_cost_cons_cons]
    have hz' : z = x ∨ z ∈ y :: ys := List.mem_cons.mp hz
    rcases hz' with hz_eq | h_in
    · rw [hz_eq, sub_self, abs_zero]
      have : 0 ≤ |x - y| := abs_nonneg _
      have : 0 ≤ list_sorting_cost (y :: ys) := random_order_online_sorting_ratio_ge_one_cost_nonneg _
      linarith
    · have h_ih := ih y h_in
      have h_tri : |x - z| ≤ |x - y| + |y - z| := abs_sub_le x y z
      linarith

lemma random_order_online_sorting_ratio_ge_one_abs_sub_le (l : List ℝ) (a b : ℝ) (ha : a ∈ l) (hb : b ∈ l) :
    |a - b| ≤ list_sorting_cost l := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      have ha' : a = x := List.mem_singleton.mp ha
      have hb' : b = x := List.mem_singleton.mp hb
      rw [ha', hb', sub_self, abs_zero]
      rfl
    | cons y ys =>
      rw [random_order_online_sorting_ratio_ge_one_cost_cons_cons]
      have ha' : a = x ∨ a ∈ y :: ys := List.mem_cons.mp ha
      have hb' : b = x ∨ b ∈ y :: ys := List.mem_cons.mp hb
      rcases ha' with ha_eq | ha_in
      · rcases hb' with hb_eq | hb_in
        · rw [ha_eq, hb_eq, sub_self, abs_zero]
          have : 0 ≤ |x - y| := abs_nonneg _
          have : 0 ≤ list_sorting_cost (y :: ys) := random_order_online_sorting_ratio_ge_one_cost_nonneg _
          linarith
        · rw [ha_eq]
          exact random_order_online_sorting_ratio_ge_one_abs_sub_head_le x (y :: ys) b (List.mem_cons.mpr (Or.inr hb_in))
      · rcases hb' with hb_eq | hb_in
        · rw [hb_eq, abs_sub_comm]
          exact random_order_online_sorting_ratio_ge_one_abs_sub_head_le x (y :: ys) a (List.mem_cons.mpr (Or.inr ha_in))
        · have h_ih := ih ha_in hb_in
          have : 0 ≤ |x - y| := abs_nonneg _
          linarith

lemma random_order_online_sorting_ratio_ge_one_array_values_apply {n m : ℕ} (y : Fin n → ℝ) (p : Fin n → Fin m)
    (hp : Function.Injective p) (i : Fin n) :
    array_values y p (p i) = some (y i) := by
  dsimp [array_values]
  have h : ∃ i', p i' = p i := ⟨i, rfl⟩
  rw [dif_pos h]
  congr
  exact hp h.choose_spec

lemma random_order_online_sorting_ratio_ge_one_opt_le_online {n m : ℕ} (hn : 0 < n)
    (y : Fin n → ℝ) (p : Fin n → Fin m) (hp : Function.Injective p) :
    opt_sorting_cost y ≤ online_sorting_cost y p := by
  dsimp [opt_sorting_cost, online_sorting_cost]
  rw [dif_pos hn]
  obtain ⟨imax, _, hmax⟩ := Finset.exists_mem_eq_sup' _ y
  obtain ⟨imin, _, hmin⟩ := Finset.exists_mem_eq_inf' _ y
  rw [hmax, hmin]
  have h1 : y imax - y imin ≤ |y imax - y imin| := le_abs_self _
  have h_in_max : y imax ∈ List.filterMap (array_values y p) (List.finRange m) := by
    rw [List.mem_filterMap]
    exact ⟨p imax, List.mem_finRange (p imax), random_order_online_sorting_ratio_ge_one_array_values_apply y p hp imax⟩
  have h_in_min : y imin ∈ List.filterMap (array_values y p) (List.finRange m) := by
    rw [List.mem_filterMap]
    exact ⟨p imin, List.mem_finRange (p imin), random_order_online_sorting_ratio_ge_one_array_values_apply y p hp imin⟩
  have h2 := random_order_online_sorting_ratio_ge_one_abs_sub_le _ (y imax) (y imin) h_in_max h_in_min
  linarith

lemma random_order_online_sorting_ratio_ge_one_sup'_comp_perm {n : ℕ} (x : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (h_ne : (Finset.univ : Finset (Fin n)).Nonempty) :
    Finset.univ.sup' h_ne (x ∘ ⇑π) = Finset.univ.sup' h_ne x := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    exact Finset.le_sup' x (Finset.mem_univ (π i))
  · apply Finset.sup'_le
    intro i _
    have h : x i = (x ∘ ⇑π) (π.symm i) := by simp
    rw [h]
    exact Finset.le_sup' (x ∘ ⇑π) (Finset.mem_univ (π.symm i))

lemma random_order_online_sorting_ratio_ge_one_inf'_comp_perm {n : ℕ} (x : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (h_ne : (Finset.univ : Finset (Fin n)).Nonempty) :
    Finset.univ.inf' h_ne (x ∘ ⇑π) = Finset.univ.inf' h_ne x := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    have h : x i = (x ∘ ⇑π) (π.symm i) := by simp
    rw [h]
    exact Finset.inf'_le (x ∘ ⇑π) (Finset.mem_univ (π.symm i))
  · apply Finset.le_inf'
    intro i _
    exact Finset.inf'_le x (Finset.mem_univ (π i))

lemma random_order_online_sorting_ratio_ge_one_opt_comp_perm {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :
    opt_sorting_cost (x ∘ ⇑π) = opt_sorting_cost x := by
  dsimp [opt_sorting_cost]
  rw [dif_pos hn, dif_pos hn]
  have h_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  congr 1
  · exact random_order_online_sorting_ratio_ge_one_sup'_comp_perm x π _
  · exact random_order_online_sorting_ratio_ge_one_inf'_comp_perm x π _

/-- For every multiset x and every online placement policy, the expected cost under random order is at least the offline optimum range. -/
theorem random_order_online_sorting_ratio_ge_one
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m)
    (R : RandomizedOnlineSortingPolicy n m) (x : Fin n → ℝ) :
    opt_sorting_cost x ≤ random_order_expected_cost R x := by
  have _ := hnm
  letI : Fintype R.Ω := R.instFintype
  have h_inner : ∀ ω : R.Ω, opt_sorting_cost x ≤
      (∑ π : Equiv.Perm (Fin n), online_sorting_cost (x ∘ ⇑π) (R.placement ω (x ∘ ⇑π))) / ↑n.factorial := by
    intro ω
    have h_fact_pos : 0 < (n.factorial : ℝ) := by positivity
    rw [le_div_iff₀ h_fact_pos]
    have h_term : ∀ π : Equiv.Perm (Fin n), opt_sorting_cost x ≤ online_sorting_cost (x ∘ ⇑π) (R.placement ω (x ∘ ⇑π)) := by
      intro π
      rw [← random_order_online_sorting_ratio_ge_one_opt_comp_perm hn x π]
      exact random_order_online_sorting_ratio_ge_one_opt_le_online hn (x ∘ ⇑π) (R.placement ω (x ∘ ⇑π)) (R.injective ω (x ∘ ⇑π))
    have h_sum : (∑ π : Equiv.Perm (Fin n), opt_sorting_cost x) ≤
        ∑ π : Equiv.Perm (Fin n), online_sorting_cost (x ∘ ⇑π) (R.placement ω (x ∘ ⇑π)) := by
      apply Finset.sum_le_sum
      intro π _
      exact h_term π
    rw [Finset.sum_const, nsmul_eq_mul] at h_sum
    have h_card : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [h_card] at h_sum
    linarith
  dsimp [random_order_expected_cost]
  have h_sum : (∑ ω : R.Ω, R.prob ω * opt_sorting_cost x) ≤
      ∑ ω : R.Ω, R.prob ω * ((∑ π : Equiv.Perm (Fin n), online_sorting_cost (x ∘ ⇑π) (R.placement ω (x ∘ ⇑π))) / ↑n.factorial) := by
    apply Finset.sum_le_sum
    intro ω _
    exact mul_le_mul_of_nonneg_left (h_inner ω) (R.prob_nonneg ω)
  have h_eq : (∑ ω : R.Ω, R.prob ω * opt_sorting_cost x) = opt_sorting_cost x := by
    calc (∑ ω : R.Ω, R.prob ω * opt_sorting_cost x)
      _ = (∑ ω : R.Ω, R.prob ω) * opt_sorting_cost x := by rw [← Finset.sum_mul]
      _ = 1 * opt_sorting_cost x := by rw [R.prob_sum]
      _ = opt_sorting_cost x := by rw [one_mul]
  linarith
