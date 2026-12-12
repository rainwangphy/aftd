import AFTD.Prelude
import AFTD.Kb.Tcs.OnlineSuffixRoundingStepPrefixExcess
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# online_suffix_rounding_step_guarantee

Topic: online_algorithms   Node: 285a691ca207

Provenance: formalization of a published result. Source: arXiv:2612.17199 Lemma 2.3

Let m be a non-zero natural number. Given pre-arrival assigned loads A, fractional loads F, and maximum job sizes M on Fin m, suppose every prefix sum of A - F is nonnegative and the total sum over all machines equals 0, and A i ≤ F i + M i and 0 ≤ M i for all i. When a job of size p > 0 arrives with eligible suffix starting at k : Fin m and fractional increments f ≥ 0 summing to p with f i = 0 for i < k, let μ be the minimum machine index where the prefix sum of A - F - f is strictly negative (or 0 if none). Then k ≤ μ, and for the updated loads A' = Function.update A μ (A μ + p), F' = F + f, and M' = Function.update M μ (max (M μ) p), every prefix sum of A' - F' is nonnegative, the total sum of A' - F' equals 0, and A' i ≤ F' i + M' i for all machines i.
-/

/-- Load and prefix-excess guarantee of the online suffix rounding rule (Lemma 2.3). -/
theorem online_suffix_rounding_step_guarantee
    (m : ℕ) [NeZero m]
    (A F M : Fin m → ℝ)
    (p : ℝ) (hp : 0 < p)
    (k : Fin m)
    (f : Fin m → ℝ)
    (hf_nonneg : ∀ i : Fin m, 0 ≤ f i)
    (hf_sum : ∑ i : Fin m, f i = p)
    (hf_outside : ∀ i : Fin m, i < k → f i = 0)
    (hP_nonneg : ∀ j : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < j), (A i - F i))
    (hP_last : (∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < (Fin.last m : Fin (m + 1))), (A i - F i)) = 0)
    (hM_bound : ∀ i : Fin m, A i ≤ F i + M i)
    (hM_nonneg : ∀ i : Fin m, 0 ≤ M i) :
    let s := Finset.univ.filter (fun (i : Fin m) =>
      (∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ i), (A h - F h - f h)) < 0)
    let μ : Fin m := if h : s.Nonempty then s.min' h else 0
    let A' := Function.update A μ (A μ + p)
    let F' := F + f
    let M' := Function.update M μ (max (M μ) p)
    k ≤ μ ∧
      (∀ j : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < j), (A' i - F' i)) ∧
      (∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < (Fin.last m : Fin (m + 1))), (A' i - F' i)) = 0 ∧
      (∀ i : Fin m, A' i ≤ F' i + M' i) := by
  intro s μ A' F' M'
  have h_prefix_excess := online_suffix_rounding_step_prefix_excess m A F p hp f hf_nonneg hf_sum hP_nonneg hP_last
  have h_prefix := h_prefix_excess.1
  have h_last := h_prefix_excess.2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  have hs : s.Nonempty := by
    refine ⟨Fin.last n, ?_⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have h_succ : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [h_succ]
    have h_univ : (Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.last (n + 1))) = Finset.univ := by
      simp [Fin.castSucc_lt_last]
    rw [h_univ]
    have h_split : (∑ h : Fin (n + 1), (A h - F h - f h)) =
        (∑ h : Fin (n + 1), (A h - F h)) - (∑ h : Fin (n + 1), f h) := by
      simp [sub_eq_add_neg, Finset.sum_add_distrib]
    rw [h_split]
    have hP_last' : (∑ h : Fin (n + 1), (A h - F h)) = 0 := by
      rw [← h_univ]
      exact hP_last
    rw [hP_last', hf_sum]
    linarith
  have hμ_def : μ = s.min' hs := dif_pos hs
  have hk_le_μ : k ≤ μ := by
    by_contra h_not_le
    have h_lt : μ < k := not_le.mp h_not_le
    have hμ_mem : μ ∈ s := by
      rw [hμ_def]
      exact Finset.min'_mem s hs
    have h_neg : (∑ h ∈ Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.succ μ), (A h - F h - f h)) < 0 :=
      (Finset.mem_filter.mp hμ_mem).2
    have h_eq : (∑ h ∈ Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.succ μ), (A h - F h - f h)) =
        (∑ h ∈ Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.succ μ), (A h - F h)) := by
      refine Finset.sum_congr rfl (fun h hh => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      rw [Fin.castSucc_lt_succ_iff] at hh
      have h_lt_k : h < k := lt_of_le_of_lt hh h_lt
      rw [hf_outside h h_lt_k, sub_zero]
    rw [h_eq] at h_neg
    have h_pos := hP_nonneg (Fin.succ μ)
    linarith
  have h_pos_pred : 0 ≤ ∑ h ∈ Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.castSucc μ), (A h - F h - f h) := by
    by_cases hμ0 : μ = 0
    · have h_empty : (Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.castSucc μ)) = ∅ := by
        rw [hμ0]
        have h0 : (Fin.castSucc (0 : Fin (n + 1)) : Fin (n + 2)) = 0 := rfl
        rw [h0]
        simp [not_lt_zero]
      rw [h_empty, Finset.sum_empty]
    · obtain ⟨u, hu⟩ := μ
      have hu0 : 0 < u := Nat.pos_of_ne_zero (fun hu0 => hμ0 (Fin.ext hu0))
      have hu' : u - 1 < n + 1 := by omega
      let pred_μ : Fin (n + 1) := ⟨u - 1, hu'⟩
      have h_succ_pred : Fin.succ pred_μ = Fin.castSucc ⟨u, hu⟩ := by
        ext
        simp [pred_μ]
        omega
      have h_lt : pred_μ < ⟨u, hu⟩ := by
        show u - 1 < u
        omega
      have h_not_mem : pred_μ ∉ s := by
        intro h_mem
        have := Finset.min'_le s pred_μ h_mem
        rw [← hμ_def] at this
        exact lt_irrefl pred_μ (lt_of_lt_of_le h_lt this)
      have h_ge : ¬ ((∑ h ∈ Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.succ pred_μ), (A h - F h - f h)) < 0) := by
        intro h_neg
        apply h_not_mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ pred_μ, h_neg⟩
      have h_ge' : 0 ≤ ∑ h ∈ Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.succ pred_μ), (A h - F h - f h) :=
        not_lt.mp h_ge
      rw [h_succ_pred] at h_ge'
      exact h_ge'
  have hM'_bound : ∀ i : Fin (n + 1), A' i ≤ F' i + M' i := by
    intro i
    by_cases hi : i = μ
    · subst hi
      have hA' : A' μ = A μ + p := Function.update_self μ (A μ + p) A
      have hM' : M' μ = max (M μ) p := Function.update_self μ (max (M μ) p) M
      have hF' : F' μ = F μ + f μ := rfl
      rw [hA', hM', hF']
      have hμ_mem : μ ∈ s := by
        rw [hμ_def]
        exact Finset.min'_mem s hs
      have h_neg : (∑ h ∈ Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.succ μ), (A h - F h - f h)) < 0 :=
        (Finset.mem_filter.mp hμ_mem).2
      have H_split : (Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.succ μ)) =
          insert μ (Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.castSucc μ)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        rw [Fin.castSucc_lt_succ_iff, le_iff_lt_or_eq, Fin.castSucc_lt_castSucc_iff]
        tauto
      have H_not_mem : μ ∉ (Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.castSucc μ)) := by
        simp
      have H_sum : (∑ h ∈ Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.succ μ), (A h - F h - f h)) =
          (A μ - F μ - f μ) + ∑ h ∈ Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.castSucc μ), (A h - F h - f h) := by
        rw [H_split, Finset.sum_insert H_not_mem]
      rw [H_sum] at h_neg
      have h_excess : A μ - F μ - f μ < 0 := by linarith
      have hp_le_max : p ≤ max (M μ) p := le_max_right (M μ) p
      linarith
    · have hA' : A' i = A i := Function.update_of_ne hi (A μ + p) A
      have hM' : M' i = M i := Function.update_of_ne hi (max (M μ) p) M
      have hF' : F' i = F i + f i := rfl
      rw [hA', hM', hF']
      have h_bound := hM_bound i
      have hf_pos := hf_nonneg i
      linarith
  exact ⟨hk_le_μ, h_prefix, h_last, hM'_bound⟩
