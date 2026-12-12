import AFTD.Prelude
import AFTD.Kb.Physics.IsGeometricGibbsCriticalQ0

/-!
# geometric_gibbs_critical_q0_unique

Topic: quantum_mechanics   Node: b067ce14fd1e

Provenance: helper lemma. arXiv:2610.35433

There exists a unique real number q in (0, 1) satisfying q^3 * (1 + q)^2 = 1.
-/

/-- Uniqueness of the critical root q_0 of q^3(1+q)^2 = 1 in (0, 1). -/
theorem geometric_gibbs_critical_q0_unique : ∃! q, is_geometric_gibbs_critical_q0 q := by
  let f : ℝ → ℝ := fun q => q ^ 3 * (1 + q) ^ 2
  have hf : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    unfold f
    fun_prop
  have hmem : (1 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    have h0 : f 0 = 0 := by norm_num [f]
    have h1 : f 1 = 4 := by norm_num [f]
    rw [h0, h1]
    norm_num
  obtain ⟨q, hqI, hqeq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hf hmem
  rw [Set.mem_Icc] at hqI
  have hq0le : 0 ≤ q := hqI.1
  have hq1le : q ≤ 1 := hqI.2
  have hq0lt : 0 < q := by
    by_contra h
    have hqle0 : q ≤ 0 := le_of_not_gt h
    have hqzero : q = 0 := le_antisymm hqle0 hq0le
    have h01 : (0 : ℝ) = 1 := by
      rw [← hqeq, hqzero]
      norm_num [f]
    norm_num at h01
  have hq1lt : q < 1 := by
    by_contra h
    have h1leq : 1 ≤ q := le_of_not_gt h
    have hqone : q = 1 := le_antisymm hq1le h1leq
    have h41 : (4 : ℝ) = 1 := by
      rw [← hqeq, hqone]
      norm_num [f]
    norm_num at h41
  refine ⟨q, ⟨hq0lt, hq1lt, hqeq⟩, ?_⟩
  intro y hy
  have hmono : StrictMonoOn f (Set.Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    have ha0 : 0 < a := ha
    have hb0 : 0 < b := hb
    have h1 : a ^ 3 < b ^ 3 :=
      pow_lt_pow_left₀ hab (le_of_lt ha0) (by norm_num : (3 : ℕ) ≠ 0)
    have h2 : (1 + a) ^ 2 < (1 + b) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num : (2 : ℕ) ≠ 0)
    exact mul_lt_mul'' h1 h2 (pow_nonneg (le_of_lt ha0) 3) (sq_nonneg (1 + a))
  have hy0 : 0 < y := hy.1
  have hyf : f y = 1 := hy.2.2
  rcases lt_trichotomy q y with hlt | heq | hgt
  · have hltf := hmono hq0lt hy0 hlt
    rw [hqeq, hyf] at hltf
    exact absurd hltf (lt_irrefl (1 : ℝ))
  · exact heq.symm
  · have hltf := hmono hy0 hq0lt hgt
    rw [hqeq, hyf] at hltf
    exact absurd hltf (lt_irrefl (1 : ℝ))
