import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# online_suffix_rounding_choice_mem_eligible

Topic: online_algorithms   Node: d65dfe79dead

Provenance: helper lemma. arXiv:2612.17199 Lemma 2.3

Let m be a non-zero natural number. Let A, F : Fin m → ℝ be pre-arrival assigned and fractional loads such that every prefix sum of A - F is nonnegative and the total sum over all machines is zero. When a job of size p > 0 arrives with fractional increments f : Fin m → ℝ summing to p such that f i = 0 for all i < k, let μ be the minimum machine index where the prefix sum of A - F - f is strictly negative (or 0 if none). Then k ≤ μ.
-/

/-- The rounding rule assigns each arrived job to an eligible machine in the suffix. -/
theorem online_suffix_rounding_choice_mem_eligible
    (m : ℕ) [NeZero m]
    (A F : Fin m → ℝ)
    (p : ℝ) (hp : 0 < p)
    (k : Fin m)
    (f : Fin m → ℝ)
    (hf_sum : ∑ i : Fin m, f i = p)
    (hf_outside : ∀ i : Fin m, i < k → f i = 0)
    (hP_nonneg : ∀ j : Fin (m + 1), 0 ≤ ∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < j), (A i - F i))
    (hP_last : (∑ i ∈ Finset.univ.filter (fun (i : Fin m) => Fin.castSucc i < (Fin.last m : Fin (m + 1))), (A i - F i)) = 0) :
    let s := Finset.univ.filter (fun (i : Fin m) =>
      (∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ i), (A h - F h - f h)) < 0)
    let μ : Fin m := if h : s.Nonempty then s.min' h else 0
    k ≤ μ := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set S := Finset.univ.filter (fun (i : Fin m) =>
      (∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ i), (A h - F h - f h)) < 0) with hS
  let lastm : Fin m := ⟨m - 1, by omega⟩
  have hPF_univ : Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < (Fin.last m : Fin (m+1))) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro h _
    rw [Fin.lt_def]
    simp only [Fin.val_castSucc, Fin.val_last]
    exact h.isLt
  have hsum_AF : (∑ h : Fin m, (A h - F h)) = 0 := by
    simpa [hPF_univ] using hP_last
  have hfilter_lastm : Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ lastm) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro h _
    rw [Fin.castSucc_lt_succ_iff, Fin.le_def]
    simp only [lastm]
    omega
  have hQ_last_neg : (∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ lastm), (A h - F h - f h)) < 0 := by
    have hsum_neg : (∑ h : Fin m, (A h - F h - f h)) = -p := by
      rw [Finset.sum_sub_distrib, hsum_AF, hf_sum]; ring
    rw [hfilter_lastm, hsum_neg]
    linarith
  have hlast_mem : lastm ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hQ_last_neg⟩
  have hS_nonempty : S.Nonempty := ⟨lastm, hlast_mem⟩
  have hbound : ∀ i ∈ S, k ≤ i := by
    intro i hi
    rw [hS, Finset.mem_filter] at hi
    have hik : ¬ i < k := by
      intro hik'
      have hfzero : ∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ i), f h = 0 := by
        apply Finset.sum_eq_zero
        intro h hh
        rw [Finset.mem_filter] at hh
        have hle : h ≤ i := (Fin.castSucc_lt_succ_iff).mp hh.2
        exact hf_outside h (lt_of_le_of_lt hle hik')
      have hQnonneg : 0 ≤ (∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ i), (A h - F h - f h)) := by
        have hsplit : (∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ i), (A h - F h - f h))
            = (∑ h ∈ Finset.univ.filter (fun (h : Fin m) => Fin.castSucc h < Fin.succ i), (A h - F h)) - 0 := by
          rw [Finset.sum_sub_distrib, hfzero]
        rw [hsplit]
        simpa using hP_nonneg (Fin.succ i)
      linarith [hi.2]
    exact not_lt.mp hik
  have hmin : k ≤ S.min' hS_nonempty := Finset.le_min' S hS_nonempty k hbound
  dsimp only
  rw [dif_pos hS_nonempty]
  exact hmin
