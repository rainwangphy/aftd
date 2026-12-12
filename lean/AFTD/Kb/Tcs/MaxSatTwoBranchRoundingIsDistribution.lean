import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSatTwoBranchRounding
import AFTD.Kb.Tcs.MaxSatCliqueSdpSolution
import AFTD.Kb.Tcs.WeightedSatClause

/-!
# max_sat_two_branch_rounding_is_distribution

Topic: approximation   Node: aff58d355998

Provenance: helper lemma. arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, Appendix A.2, first two conjuncts of explicitAlg45_rounding_801 (PR-2578)

For every formula F and feasible solution sol of SDP_{4/5}(F), max_sat_two_branch_rounding sol is a probability distribution on assignments: every value is nonnegative and the values sum to 1.
-/

theorem in1850_unit_dot_bounds {d : ℕ} (a b : Fin d → ℝ) (ha : dotProduct a a = 1) (hb : dotProduct b b = 1) :
    -1 ≤ dotProduct a b ∧ dotProduct a b ≤ 1 := by
  have h1 : ∑ i, (a i - b i) ^ 2 = dotProduct a a - 2 * dotProduct a b + dotProduct b b := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  have h2 : ∑ i, (a i + b i) ^ 2 = dotProduct a a + 2 * dotProduct a b + dotProduct b b := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  have h3 : 0 ≤ ∑ i, (a i - b i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have h4 : 0 ≤ ∑ i, (a i + b i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  constructor <;> linarith

theorem in1850_bool_prod_sum_one {n : ℕ} (f : Fin n → Bool → ℝ) (hf : ∀ i, f i true + f i false = 1) :
    ∑ σ : Fin n → Bool, ∏ i, f i (σ i) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool)) f
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp [hf]

theorem max_sat_two_branch_rounding_is_distribution {n : ℕ} (F : List (WeightedSatClause n)) (sol : MaxSatCliqueSdpSolution F) :
    (∀ σ : Fin n → Bool, 0 ≤ max_sat_two_branch_rounding sol σ) ∧
    (∑ σ : Fin n → Bool, max_sat_two_branch_rounding sol σ = 1) := by
  have hy : ∀ i : Fin n, 0 ≤ (1 + dotProduct sol.v0 (sol.v i)) / 2 ∧ (1 + dotProduct sol.v0 (sol.v i)) / 2 ≤ 1 := by
    intro i
    obtain ⟨h1, h2⟩ := in1850_unit_dot_bounds sol.v0 (sol.v i) sol.v0_unit (sol.v_unit i)
    constructor <;> linarith
  constructor
  · intro σ
    unfold max_sat_two_branch_rounding
    apply add_nonneg
    · apply mul_nonneg (by norm_num)
      apply Finset.prod_nonneg
      intro i _
      split_ifs
      · exact (hy i).1
      · linarith [(hy i).2]
    · apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro σ0 _
      apply mul_nonneg MeasureTheory.measureReal_nonneg
      apply Finset.prod_nonneg
      intro i _
      split_ifs <;> norm_num
  · have hA : ∀ a : Fin (n + 1) → ℝ, MeasurableSet {g : Fin (n + 1) → ℝ | 0 ≤ dotProduct g a} := by
      intro a
      exact measurableSet_le measurable_const
        (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).mul_const _))
    have hPm : ∀ i : Fin n, MeasurableSet {g : Fin (n + 1) → ℝ |
        (0 ≤ dotProduct g sol.v0) ↔ (0 ≤ dotProduct g (sol.v i))} := by
      intro i
      have e : {g : Fin (n + 1) → ℝ | (0 ≤ dotProduct g sol.v0) ↔ (0 ≤ dotProduct g (sol.v i))}
          = ({g | 0 ≤ dotProduct g sol.v0} ∩ {g | 0 ≤ dotProduct g (sol.v i)}) ∪
            ({g | 0 ≤ dotProduct g sol.v0}ᶜ ∩ {g | 0 ≤ dotProduct g (sol.v i)}ᶜ) := by
        ext g
        simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        tauto
      rw [e]
      exact ((hA _).inter (hA _)).union ((hA _).compl.inter (hA _).compl)
    obtain ⟨T, hT⟩ : ∃ T : (Fin (n + 1) → ℝ) → (Fin n → Bool), ∀ g i,
        T g i = decide ((0 ≤ dotProduct g sol.v0) ↔ (0 ≤ dotProduct g (sol.v i))) := ⟨_, fun _ _ => rfl⟩
    have hset : ∀ σ0 : Fin n → Bool, {g : Fin (n + 1) → ℝ | ∀ i : Fin n,
        σ0 i = decide ((0 ≤ dotProduct g sol.v0) ↔ (0 ≤ dotProduct g (sol.v i)))} = T ⁻¹' {σ0} := by
      intro σ0
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, hT]
      exact forall_congr' (fun i => eq_comm)
    have hSm : ∀ σ0 : Fin n → Bool, MeasurableSet (T ⁻¹' {σ0}) := by
      intro σ0
      have e : T ⁻¹' {σ0} = ⋂ i : Fin n, {g : Fin (n + 1) → ℝ | T g i = σ0 i} := by
        ext g; simp [funext_iff]
      rw [e]
      apply MeasurableSet.iInter
      intro i
      cases h : σ0 i
      · have e2 : {g : Fin (n + 1) → ℝ | T g i = false} =
            {g : Fin (n + 1) → ℝ | (0 ≤ dotProduct g sol.v0) ↔ (0 ≤ dotProduct g (sol.v i))}ᶜ := by
          ext g; simp [hT]
        rw [e2]; exact (hPm i).compl
      · have e2 : {g : Fin (n + 1) → ℝ | T g i = true} =
            {g : Fin (n + 1) → ℝ | (0 ≤ dotProduct g sol.v0) ↔ (0 ≤ dotProduct g (sol.v i))} := by
          ext g; simp [hT]
        rw [e2]; exact hPm i
    have hmeas : ∑ σ0 : Fin n → Bool,
        (MeasureTheory.Measure.pi (fun _ : Fin (n + 1) => ProbabilityTheory.gaussianReal 0 1)).real (T ⁻¹' {σ0}) = 1 := by
      rw [MeasureTheory.sum_measureReal_preimage_singleton Finset.univ (fun y _ => hSm y)]
      simp
    unfold max_sat_two_branch_rounding
    simp_rw [hset]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hb1 : ∑ σ : Fin n → Bool, ∏ i : Fin n, (if σ i then (1 + dotProduct sol.v0 (sol.v i)) / 2
        else 1 - (1 + dotProduct sol.v0 (sol.v i)) / 2) = 1 := by
      have h := in1850_bool_prod_sum_one (fun (i : Fin n) (b : Bool) => if b then (1 + dotProduct sol.v0 (sol.v i)) / 2
        else 1 - (1 + dotProduct sol.v0 (sol.v i)) / 2) (by intro i; simp)
      exact h
    have hb2 : ∀ σ0 : Fin n → Bool, ∑ σ : Fin n → Bool, ∏ i : Fin n,
        (if σ i = σ0 i then (399 / 500 : ℝ) else 1 - 399 / 500) = 1 := by
      intro σ0
      have h := in1850_bool_prod_sum_one (fun (i : Fin n) (b : Bool) => if b = σ0 i then (399 / 500 : ℝ) else 1 - 399 / 500)
        (by intro i; cases σ0 i <;> simp <;> norm_num)
      exact h
    rw [hb1]
    simp_rw [hb2, mul_one]
    rw [hmeas]
    norm_num
