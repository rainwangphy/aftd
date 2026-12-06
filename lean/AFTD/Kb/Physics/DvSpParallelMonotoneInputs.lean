import AFTD.Prelude
import AFTD.Kb.Physics.DvSpParallel
import AFTD.Kb.Physics.DvSpLargeSchmidt

/-!
# dv_sp_parallel_monotone_inputs

Topic: quantum_mechanics   Node: 327637f65328

Provenance: helper lemma.

The binary concurrence parallel rule is nondecreasing separately in its two inputs on the unit interval.
-/

theorem dv_sp_parallel_monotone_inputs (a b a' b' : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) (ha' : a' ∈ Set.Icc 0 1) (hb' : b' ∈ Set.Icc 0 1) (haa : a ≤ a') (hbb : b ≤ b') : dv_sp_parallel a b ≤ dv_sp_parallel a' b' := by
  have hlo : ∀ c ∈ Set.Icc (0:ℝ) 1,
      (1:ℝ)/2 ≤ dv_sp_large_schmidt c ∧ dv_sp_large_schmidt c ≤ 1 := by
    intro c hc
    obtain ⟨hc0, hc1⟩ := hc
    simp only [dv_sp_large_schmidt]
    constructor
    · have : (0:ℝ) ≤ Real.sqrt (1 - c^2) := Real.sqrt_nonneg _
      linarith
    · have : Real.sqrt (1 - c^2) ≤ 1 := by
        rw [Real.sqrt_le_one]; linarith [sq_nonneg c]
      linarith
  have hanti : ∀ c d : ℝ, 0 ≤ c → c ≤ d → dv_sp_large_schmidt d ≤ dv_sp_large_schmidt c := by
    intro c d h0 hcd
    simp only [dv_sp_large_schmidt]
    have hsq : c^2 ≤ d^2 := by nlinarith
    have hle : 1 - d^2 ≤ 1 - c^2 := by linarith
    have := Real.sqrt_le_sqrt hle
    linarith
  have hLa := hlo a ha
  have hLb := hlo b hb
  have hLa' := hlo a' ha'
  have hLb' := hlo b' hb'
  have hA : dv_sp_large_schmidt a' * dv_sp_large_schmidt b'
      ≤ dv_sp_large_schmidt a * dv_sp_large_schmidt b := by
    refine mul_le_mul (hanti a a' ha.1 haa) (hanti b b' hb.1 hbb) ?_ ?_
    · linarith [hLb'.1]
    · linarith [hLa.1]
  have hA1 : dv_sp_large_schmidt a * dv_sp_large_schmidt b ≤ 1 := by
    nlinarith [hLa.1, hLa.2, hLb.1, hLb.2]
  have key : ∀ p p' : ℝ, (1:ℝ)/2 ≤ p' → p' ≤ p → p ≤ 1 →
      2 * Real.sqrt (p * (1 - p)) ≤ 2 * Real.sqrt (p' * (1 - p')) := by
    intro p p' h1 h2 h3
    have hp : (0:ℝ) ≤ p := by linarith
    have hprod : p * (1 - p) ≤ p' * (1 - p') := by nlinarith
    have h0 : (0:ℝ) ≤ p * (1 - p) := by nlinarith
    have := Real.sqrt_le_sqrt hprod
    linarith
  simp only [dv_sp_parallel]
  exact key _ _ (le_max_left _ _) (max_le_max le_rfl hA) (max_le (by norm_num) hA1)
