import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# online_suffix_rounding_step_load_bound

Topic: online_algorithms   Node: ef64c2867704

Provenance: helper lemma. arXiv:2612.17199 Lemma 2.3

Let m be a non-zero natural number. Let A, F, M : Fin m → ℝ such that every prefix sum of A - F is nonnegative, the total sum over all machines is zero, and A i ≤ F i + M i for all i. When a job of size p > 0 arrives with fractional increments f ≥ 0 summing to p, let μ be the minimum machine index where the prefix sum of A - F - f is strictly negative (or 0 if none). Then for the updated loads A' = Function.update A μ (A μ + p), F' = F + f, and M' = Function.update M μ (max (M μ) p), we have A' i ≤ F' i + M' i for all i.
-/

/-- Each machine's updated assigned load is bounded by fractional load plus maximum assigned job size. -/
theorem online_suffix_rounding_step_load_bound
    (m : ℕ) [NeZero m]
    (A F M : Fin m → ℝ)
    (p : ℝ) (hp : 0 < p)
    (f : Fin m → ℝ)
    (hf_nonneg : ∀ i : Fin m, 0 ≤ f i)
    (hf_sum : ∑ i : Fin m, f i = p)
    (hP_nonneg : ∀ j : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < j), (A i - F i))
    (hP_last : (∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < (Fin.last m : Fin (m + 1))), (A i - F i)) = 0)
    (hM_bound : ∀ i : Fin m, A i ≤ F i + M i) :
    let s := Finset.univ.filter (fun (i : Fin m) =>
      (∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ i), (A h - F h - f h)) < 0)
    let μ : Fin m := if h : s.Nonempty then s.min' h else 0
    let A' := Function.update A μ (A μ + p)
    let F' := F + f
    let M' := Function.update M μ (max (M μ) p)
    ∀ i : Fin m, A' i ≤ F' i + M' i := by
  dsimp only
  set s : Finset (Fin m) := Finset.univ.filter (fun (i : Fin m) =>
      (∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ i), (A h - F h - f h)) < 0) with hs_def
  set μ : Fin m := if h : s.Nonempty then s.min' h else 0 with hμ_def
  have hAf : ∑ i : Fin m, (A i - F i) = 0 := by
    rw [← hP_last]
    congr 1
    exact (Finset.filter_true_of_mem (fun i _ => Fin.castSucc_lt_last i)).symm
  have hsum : ∑ h : Fin m, (A h - F h - f h) = -p := by
    rw [Finset.sum_sub_distrib, hAf, hf_sum]; ring
  have hs : s.Nonempty := by
    rw [hs_def]
    let ilast : Fin m := ⟨m - 1, by have := Nat.pos_of_ne_zero (NeZero.ne m); omega⟩
    refine ⟨ilast, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have hsucc : Fin.succ ilast = (Fin.last m : Fin (m+1)) := by
      apply Fin.ext
      simp [Fin.succ_mk, Fin.last, ilast]
      have := Nat.pos_of_ne_zero (NeZero.ne m); omega
    rw [hsucc, Finset.filter_true_of_mem (fun i _ => Fin.castSucc_lt_last i), hsum]
    linarith
  have hμ : μ = s.min' hs := by rw [hμ_def]; exact dif_pos hs
  have hμmem : μ ∈ s := by rw [hμ]; exact Finset.min'_mem s hs
  have hQμ : (∑ h ∈ Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.succ μ), (A h - F h - f h)) < 0 := by
    rw [hs_def] at hμmem
    exact (Finset.mem_filter.mp hμmem).2
  have hmin : ∀ y ∈ s, μ ≤ y := by
    intro y hy
    rw [hμ]
    exact Finset.min'_le s y hy
  have hsplit : (∑ h ∈ Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.succ μ), (A h - F h - f h))
      = (∑ h ∈ Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.castSucc μ), (A h - F h - f h)) + (A μ - F μ - f μ) := by
    have hfilter : Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.succ μ)
        = insert μ (Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.castSucc μ)) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      constructor <;> intro hh <;> omega
    rw [hfilter]
    have hnot : μ ∉ Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.castSucc μ) := by simp
    rw [Finset.sum_insert hnot]
    ring
  have hQt : 0 ≤ (∑ h ∈ Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.castSucc μ), (A h - F h - f h)) := by
    by_cases hz : μ = 0
    · rw [hz]
      have hzero : (∑ h ∈ Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.castSucc (0 : Fin m)), (A h - F h - f h)) = 0 := by
        rw [Finset.sum_eq_zero]
        intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        rw [Fin.castSucc_lt_castSucc_iff] at hh
        exact absurd hh (Fin.not_lt_zero h)
      linarith
    · have hpos : 0 < μ := Fin.pos_iff_ne_zero.mpr hz
      let k : Fin m := ⟨μ.val - 1, by omega⟩
      have hklt : k < μ := by rw [Fin.lt_def]; simp [k]; omega
      have hsucc : Fin.succ k = Fin.castSucc μ := by
        apply Fin.ext
        simp [Fin.succ_mk, Fin.val_castSucc, k]
        omega
      have hknot : k ∉ s := by
        intro hk
        exact (not_le.mpr hklt) (hmin k hk)
      have hQk : 0 ≤ (∑ h ∈ Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.succ k), (A h - F h - f h)) := by
        rw [hs_def] at hknot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hknot
        exact not_lt.mp hknot
      have heq : (∑ h ∈ Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.castSucc μ), (A h - F h - f h))
          = (∑ h ∈ Finset.univ.filter (fun h : Fin m => Fin.castSucc h < Fin.succ k), (A h - F h - f h)) := by
        rw [← hsucc]
      rw [heq]; exact hQk
  have hgμ : A μ - F μ - f μ < 0 := by linarith [hQμ, hQt, hsplit]
  intro i
  show Function.update A μ (A μ + p) i ≤ (F + f) i + Function.update M μ (max (M μ) p) i
  rw [Function.update_apply, Function.update_apply, Pi.add_apply]
  by_cases hi : i = μ
  · rw [if_pos hi, if_pos hi, hi]
    have hM : p ≤ max (M μ) p := le_max_right _ _
    linarith [hgμ, hM]
  · rw [if_neg hi, if_neg hi]
    have hM := hM_bound i
    have hf := hf_nonneg i
    linarith
