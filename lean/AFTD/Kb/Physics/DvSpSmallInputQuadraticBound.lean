import AFTD.Prelude
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.DvSpParallelLeAdd
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpLargeSchmidt
import AFTD.Kb.Physics.DvSpParallel

/-!
# dv_sp_small_input_quadratic_bound

Topic: quantum_mechanics   Node: b7c97e84d827

Provenance: helper lemma.

Every series-parallel concurrence tree with shortest terminal path at least two has a positive constant K such that its output is at most K times c squared for all c in the unit interval.
-/

theorem dv_sp_small_input_quadratic_bound (H : SeriesParallelTree) (hd : 2 ≤ sp_tree_min_path_len H) : ∃ K : ℝ, 0 < K ∧ ∀ c ∈ Set.Icc (0:ℝ) 1, dv_sp_concurrence_eval H c ≤ K*c^2 := by
  have hlsn : ∀ c ∈ Set.Icc (0:ℝ) 1, 0 ≤ dv_sp_large_schmidt c := by
    intro c _
    unfold dv_sp_large_schmidt
    have h : 0 ≤ Real.sqrt (1 - c^2) := Real.sqrt_nonneg _
    linarith
  have hlso : ∀ c ∈ Set.Icc (0:ℝ) 1, dv_sp_large_schmidt c ≤ 1 := by
    intro c hc
    obtain ⟨hc0, hc1⟩ := hc
    unfold dv_sp_large_schmidt
    have h2 : Real.sqrt (1 - c^2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    linarith
  have hpar : ∀ (a b : ℝ), a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
      dv_sp_parallel a b ∈ Set.Icc (0:ℝ) 1 := by
    intro a b ha hb
    obtain ⟨ha0, ha1⟩ := ha
    obtain ⟨hb0, hb1⟩ := hb
    have hsa0 := hlsn a (Set.mem_Icc.mpr ⟨ha0, ha1⟩)
    have hsa1 := hlso a (Set.mem_Icc.mpr ⟨ha0, ha1⟩)
    have hsb0 := hlsn b (Set.mem_Icc.mpr ⟨hb0, hb1⟩)
    have hsb1 := hlso b (Set.mem_Icc.mpr ⟨hb0, hb1⟩)
    have hprod0 : 0 ≤ dv_sp_large_schmidt a * dv_sp_large_schmidt b := mul_nonneg hsa0 hsb0
    have hprod1 : dv_sp_large_schmidt a * dv_sp_large_schmidt b ≤ 1 := by nlinarith
    unfold dv_sp_parallel
    set p := max (1/2) (dv_sp_large_schmidt a * dv_sp_large_schmidt b) with hp
    have hp0 : 1/2 ≤ p := le_max_left _ _
    have hp1 : p ≤ 1 := max_le (by norm_num) hprod1
    have hq0 : 0 ≤ p * (1 - p) := by nlinarith
    have hq1 : p * (1 - p) ≤ 1/4 := by nlinarith
    constructor
    · have : 0 ≤ Real.sqrt (p * (1-p)) := Real.sqrt_nonneg _
      linarith
    · have hle : Real.sqrt (p*(1-p)) ≤ 1/2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by nlinarith⟩
      linarith
  have key : ∀ H : SeriesParallelTree,
      (∃ L : ℝ, 0 < L ∧ ∀ c ∈ Set.Icc (0:ℝ) 1,
        0 ≤ dv_sp_concurrence_eval H c ∧ dv_sp_concurrence_eval H c ≤ 1 ∧
        dv_sp_concurrence_eval H c ≤ L * c) ∧
      (2 ≤ sp_tree_min_path_len H → ∃ Q : ℝ, 0 < Q ∧ ∀ c ∈ Set.Icc (0:ℝ) 1,
        dv_sp_concurrence_eval H c ≤ Q * c^2) := by
    intro H0
    induction H0 with
    | leaf =>
      refine ⟨⟨1, by norm_num, ?_⟩, ?_⟩
      · intro c hc
        obtain ⟨hc0, hc1⟩ := hc
        rw [dv_sp_concurrence_eval.eq_def]
        exact ⟨hc0, hc1, by linarith⟩
      · intro h
        rw [sp_tree_min_path_len.eq_def] at h
        norm_num at h
    | series A B ihA ihB =>
      obtain ⟨⟨LA, hLA0, hLA⟩, _hQA⟩ := ihA
      obtain ⟨⟨LB, hLB0, hLB⟩, _hQB⟩ := ihB
      refine ⟨⟨LA*LB, mul_pos hLA0 hLB0, ?_⟩, ?_⟩
      · intro c hc
        obtain ⟨hc0, hc1⟩ := hc
        obtain ⟨hA0, hA1, hAle⟩ := hLA c ⟨hc0, hc1⟩
        obtain ⟨hB0, hB1, hBle⟩ := hLB c ⟨hc0, hc1⟩
        rw [dv_sp_concurrence_eval.eq_def]
        have hLc : 0 ≤ LA * c := mul_nonneg hLA0.le hc0
        have hprod_le : dv_sp_concurrence_eval A c * dv_sp_concurrence_eval B c
            ≤ (LA*c)*(LB*c) := mul_le_mul hAle hBle hB0 hLc
        have hsq : c^2 ≤ c := by nlinarith
        refine ⟨mul_nonneg hA0 hB0, by nlinarith, ?_⟩
        have heq : (LA*c)*(LB*c) = LA*LB*c^2 := by ring
        nlinarith [mul_nonneg (mul_nonneg hLA0.le hLB0.le) (sub_nonneg.mpr hsq)]
      · intro h
        refine ⟨LA*LB, mul_pos hLA0 hLB0, ?_⟩
        intro c hc
        obtain ⟨hc0, hc1⟩ := hc
        obtain ⟨hA0, hA1, hAle⟩ := hLA c ⟨hc0, hc1⟩
        obtain ⟨hB0, hB1, hBle⟩ := hLB c ⟨hc0, hc1⟩
        rw [dv_sp_concurrence_eval.eq_def]
        have hLc : 0 ≤ LA * c := mul_nonneg hLA0.le hc0
        have hprod_le : dv_sp_concurrence_eval A c * dv_sp_concurrence_eval B c
            ≤ (LA*c)*(LB*c) := mul_le_mul hAle hBle hB0 hLc
        have heq : (LA*c)*(LB*c) = LA*LB*c^2 := by ring
        nlinarith
    | parallel A B ihA ihB =>
      obtain ⟨⟨LA, hLA0, hLA⟩, hQA⟩ := ihA
      obtain ⟨⟨LB, hLB0, hLB⟩, hQB⟩ := ihB
      refine ⟨⟨LA+LB, by linarith, ?_⟩, ?_⟩
      · intro c hc
        obtain ⟨hc0, hc1⟩ := hc
        obtain ⟨hA0, hA1, hAle⟩ := hLA c ⟨hc0, hc1⟩
        obtain ⟨hB0, hB1, hBle⟩ := hLB c ⟨hc0, hc1⟩
        rw [dv_sp_concurrence_eval.eq_def]
        obtain ⟨hp0, hp1⟩ := hpar _ _ ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
        have hle := dv_sp_parallel_le_add (dv_sp_concurrence_eval A c)
          (dv_sp_concurrence_eval B c) ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
        refine ⟨hp0, hp1, ?_⟩
        nlinarith
      · intro h
        rw [sp_tree_min_path_len.eq_def] at h
        have hA2 : 2 ≤ sp_tree_min_path_len A := le_trans h (min_le_left _ _)
        have hB2 : 2 ≤ sp_tree_min_path_len B := le_trans h (min_le_right _ _)
        obtain ⟨QA, hQA0, hQAle⟩ := hQA hA2
        obtain ⟨QB, hQB0, hQBle⟩ := hQB hB2
        refine ⟨QA+QB, by linarith, ?_⟩
        intro c hc
        obtain ⟨hc0, hc1⟩ := hc
        obtain ⟨hA0, hA1, hAle⟩ := hLA c ⟨hc0, hc1⟩
        obtain ⟨hB0, hB1, hBle⟩ := hLB c ⟨hc0, hc1⟩
        rw [dv_sp_concurrence_eval.eq_def]
        have hle := dv_sp_parallel_le_add (dv_sp_concurrence_eval A c)
          (dv_sp_concurrence_eval B c) ⟨hA0, hA1⟩ ⟨hB0, hB1⟩
        have hAq := hQAle c ⟨hc0, hc1⟩
        have hBq := hQBle c ⟨hc0, hc1⟩
        nlinarith
  obtain ⟨_, hQ⟩ := key H
  exact hQ hd
