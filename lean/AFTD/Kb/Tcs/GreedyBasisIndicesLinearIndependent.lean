import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# greedy_basis_indices_linearIndependent

Topic: combinatorics   Node: ca2026609a1e

Provenance: helper lemma. arXiv:2612.10695, Theorem 1

The vectors in the greedy basis B of a sequence of vectors v : Fin N → Fin d → ℝ are linearly independent over ℝ.
-/

open scoped Classical in
/-- The vectors of the greedy basis of a sequence of vectors are linearly independent. -/
theorem greedy_basis_indices_linearIndependent {d N : ℕ} (v : Fin N → Fin d → ℝ) :
    let B : Finset (Fin N) :=
      Finset.univ.filter (fun k ↦ v k ∉ Submodule.span ℝ (v '' {i : Fin N | i < k}))
    LinearIndependent ℝ (fun (i : B) ↦ v i.val) := by
  classical
  let B : Finset (Fin N) :=
    Finset.univ.filter (fun k ↦ v k ∉ Submodule.span ℝ (v '' {i : Fin N | i < k}))
  change LinearIndependent ℝ (fun (i : B) ↦ v i.val)
  have span_of_support : ∀ {k : B} {c : B →₀ ℝ},
      (Finsupp.linearCombination ℝ (fun j : B ↦ v j.val)) c = v k.val →
      (∀ j : B, c j ≠ 0 → j.val < k.val) →
      v k.val ∈ Submodule.span ℝ (v '' {n : Fin N | n < k.val}) := by
    intro k c hc hcs
    have hsmall : v k.val ∈ Submodule.span ℝ ((fun j : B ↦ v j.val) '' {j : B | j.val < k.val}) := by
      rw [← hc]
      refine (Finsupp.mem_span_image_iff_linearCombination ℝ).2 ⟨c, ?_, rfl⟩
      exact (Finsupp.mem_supported ℝ c).2 (by
        intro j hj
        exact hcs j (Finsupp.mem_support_iff.mp hj))
    exact (Submodule.span_mono (by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨j.val, hj, rfl⟩)) hsmall
  rw [linearIndependent_iff_notMem_span]
  intro i hi
  obtain ⟨l, hlmem, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hi
  have hlsupp : (l.support : Set B) ⊆ (Set.univ \ {i} : Set B) :=
    (Finsupp.mem_supported ℝ l).1 hlmem
  have hnot : v i.val ∉ Submodule.span ℝ (v '' {n : Fin N | n < i.val}) :=
    (Finset.mem_filter.mp i.property).2
  have hl_ne : l ≠ 0 := by
    intro hl0
    have hizero : v i.val = 0 := by
      rw [← hl, hl0]
      simp
    exact hnot (by rw [hizero]; exact Submodule.zero_mem _)
  let S : Finset B := l.support
  have hS : S.Nonempty := Finsupp.support_nonempty_iff.mpr hl_ne
  let k : B := S.max' hS
  have hk_mem : k ∈ S := Finset.max'_mem S hS
  have hk_max : ∀ j ∈ S, j ≤ k := fun j hj => Finset.le_max' S j hj
  have hk_supp : l k ≠ 0 := Finsupp.mem_support_iff.mp hk_mem
  have hk_ne_i : k ≠ i := by
    intro hki
    have : k ∉ (Set.univ \ {i} : Set B) := by simp [hki]
    exact this (hlsupp hk_mem)
  rcases lt_or_gt_of_ne hk_ne_i with hk_lt_i | hi_lt_k
  · have hls : ∀ j : B, l j ≠ 0 → j.val < i.val := by
      intro j hj
      have hjS : j ∈ S := Finsupp.mem_support_iff.mpr hj
      exact lt_of_le_of_lt (hk_max j hjS) hk_lt_i
    exact hnot (span_of_support hl hls)
  · let c : B →₀ ℝ := (l k)⁻¹ • (Finsupp.single i 1 - Finsupp.erase k l)
    have herase : (Finsupp.linearCombination ℝ (fun j : B ↦ v j.val)) (Finsupp.erase k l)
        = v i.val - l k • v k.val := by
      have h := congrArg (Finsupp.linearCombination ℝ (fun j : B ↦ v j.val))
        (Finsupp.erase_add_single k l)
      rw [map_add, Finsupp.linearCombination_single, hl] at h
      rw [eq_sub_iff_add_eq]
      exact h
    have hc : (Finsupp.linearCombination ℝ (fun j : B ↦ v j.val)) c = v k.val := by
      calc
        (Finsupp.linearCombination ℝ (fun j : B ↦ v j.val)) c
            = (l k)⁻¹ • ((Finsupp.linearCombination ℝ (fun j : B ↦ v j.val))
                (Finsupp.single i 1 - Finsupp.erase k l)) := by
                simp [c]
        _ = (l k)⁻¹ • (v i.val - (v i.val - l k • v k.val)) := by
                rw [map_sub, Finsupp.linearCombination_single, one_smul, herase]
        _ = (l k)⁻¹ • (l k • v k.val) := by rw [sub_sub_cancel]
        _ = v k.val := by rw [smul_smul, inv_mul_cancel₀ hk_supp, one_smul]
    have hcs : ∀ j : B, c j ≠ 0 → j.val < k.val := by
      intro j hcj
      by_contra hlt
      have hkjle : k ≤ j := not_lt.mp hlt
      apply hcj
      by_cases hjk : j = k
      · subst j
        simp [c, Finsupp.single_eq_of_ne (ne_of_gt hi_lt_k)]
      · have hkj : k < j := lt_of_le_of_ne hkjle (Ne.symm hjk)
        have hji : j ≠ i := by
          intro hji
          subst j
          exact (not_lt_of_ge hkjle) hi_lt_k
        have hjl : l j = 0 := by
          by_contra hjl
          have hjS : j ∈ S := Finsupp.mem_support_iff.mpr hjl
          exact (not_le_of_gt hkj) (hk_max j hjS)
        simp [c, Finsupp.single_eq_of_ne hji, hjk, hjl]
    have hnotk : v k.val ∉ Submodule.span ℝ (v '' {n : Fin N | n < k.val}) :=
      (Finset.mem_filter.mp k.property).2
    exact hnotk (span_of_support hc hcs)
