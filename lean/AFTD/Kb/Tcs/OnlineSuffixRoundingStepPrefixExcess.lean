import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# online_suffix_rounding_step_prefix_excess

Topic: online_algorithms   Node: 9e428143fba6

Provenance: helper lemma. arXiv:2612.17199 Lemma 2.3

In the online suffix rounding rule on m ≥ 1 machines, when a job of size p > 0 arrives with fractional increments summing to p, if the pre-arrival prefix excesses are nonnegative with equality at m, then after assigning the job to the first machine μ where temporary excess is negative and updating the cumulative sizes, all updated prefix excesses are nonnegative and the total excess at m remains zero.
-/

lemma online_suffix_rounding_step_prefix_excess_sum_update
    {m : ℕ} (A F : Fin m → ℝ) (p : ℝ) (f : Fin m → ℝ) (μ : Fin m) (S : Finset (Fin m)) :
    let A' := Function.update A μ (A μ + p)
    let F' := F + f
    ∑ i ∈ S, (A' i - F' i) =
      (∑ i ∈ S, (A i - F i - f i)) + (if μ ∈ S then p else 0) := by
  intro A' F'
  have h_split : ∀ i ∈ S, A' i - F' i = (A i - F i - f i) + (if i = μ then p else 0) := by
    intro i _
    dsimp [A', F']
    rw [Function.update_apply]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib]
  congr 1
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem μ h]
    · simp
    · intro x _ hx; simp [hx]
  · apply Finset.sum_eq_zero
    intro x hx
    have : x ≠ μ := by rintro rfl; exact h hx
    simp [this]

/-- The updated prefix excesses remain nonnegative and total excess remains zero. -/
theorem online_suffix_rounding_step_prefix_excess
    (m : ℕ) [NeZero m]
    (A F : Fin m → ℝ)
    (p : ℝ) (hp : 0 < p)
    (f : Fin m → ℝ)
    (hf_nonneg : ∀ i : Fin m, 0 ≤ f i)
    (hf_sum : ∑ i : Fin m, f i = p)
    (hP_nonneg : ∀ j : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < j), (A i - F i))
    (hP_last : (∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < (Fin.last m : Fin (m + 1))), (A i - F i)) = 0) :
    let s := Finset.univ.filter (fun (i : Fin m) =>
      (∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ i), (A h - F h - f h)) < 0)
    let μ : Fin m := if h : s.Nonempty then s.min' h else 0
    let A' := Function.update A μ (A μ + p)
    let F' := F + f
    (∀ j : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < j), (A' i - F' i)) ∧
      (∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < (Fin.last m : Fin (m + 1))), (A' i - F' i)) = 0 := by
  intro s μ A' F'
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
  have hμ : μ = s.min' hs := dif_pos hs
  constructor
  · intro j
    induction j using Fin.cases with
    | zero =>
      have : (Finset.univ.filter (fun (i : Fin (n + 1)) => Fin.castSucc i < (0 : Fin (n + 2)))) = ∅ := by
        simp [not_lt_zero]
      rw [this, Finset.sum_empty]
    | succ k =>
      let S := Finset.univ.filter (fun (i : Fin (n + 1)) => Fin.castSucc i < Fin.succ k)
      have hS : ∑ i ∈ S, (A' i - F' i) = (∑ i ∈ S, (A i - F i - f i)) + (if μ ∈ S then p else 0) :=
        online_suffix_rounding_step_prefix_excess_sum_update A F p f μ S
      change 0 ≤ ∑ i ∈ S, (A' i - F' i)
      rw [hS]
      by_cases hj : Fin.castSucc μ < Fin.succ k
      · have hjS : μ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hj⟩
        rw [if_pos hjS]
        have h_sub : (∑ i ∈ S, (A i - F i - f i)) = (∑ i ∈ S, (A i - F i)) - (∑ i ∈ S, f i) := by
          simp [sub_eq_add_neg, Finset.sum_add_distrib]
        have hf_le : ∑ i ∈ S, f i ≤ p := by
          rw [← hf_sum]
          exact Finset.sum_le_univ_sum_of_nonneg hf_nonneg
        have hP_le := hP_nonneg (Fin.succ k)
        linarith
      · have hjS : μ ∉ S := fun h => hj (Finset.mem_filter.mp h).2
        rw [if_neg hjS, add_zero]
        have h_le : k.succ ≤ Fin.castSucc μ := not_lt.mp hj
        have h_lt : k < μ := Fin.succ_le_castSucc_iff.mp h_le
        have hk_not_mem : k ∉ s := by
          intro hks
          have h_min := Finset.min'_le s k hks
          rw [← hμ] at h_min
          have := lt_of_lt_of_le h_lt h_min
          exact lt_irrefl k this
        have hk_ge : ¬ ((∑ h ∈ Finset.univ.filter (fun (h : Fin (n + 1)) => Fin.castSucc h < Fin.succ k), (A h - F h - f h)) < 0) := by
          intro h_neg
          exact hk_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h_neg⟩)
        exact not_lt.mp hk_ge
  · have hS : (Finset.univ.filter (fun (i : Fin (n + 1)) => Fin.castSucc i < (Fin.last (n + 1) : Fin (n + 2)))) = Finset.univ := by
      simp [Fin.castSucc_lt_last]
    rw [online_suffix_rounding_step_prefix_excess_sum_update, hS]
    have hμ_univ : μ ∈ Finset.univ := Finset.mem_univ μ
    simp only [hμ_univ, ite_true]
    have h_sub : (∑ i : Fin (n + 1), (A i - F i - f i)) = (∑ i : Fin (n + 1), (A i - F i)) - (∑ i : Fin (n + 1), f i) := by
      simp [sub_eq_add_neg, Finset.sum_add_distrib]
    have hP_last' : (∑ i : Fin (n + 1), (A i - F i)) = 0 := by
      rw [← hS]
      exact hP_last
    rw [h_sub, hP_last', hf_sum]
    ring
