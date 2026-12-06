import AFTD.Prelude
import AFTD.Kb.Physics.DvSpParallel
import AFTD.Kb.Physics.DvSpLargeSchmidt

/-!
# dv_sp_parallel_schmidt_loss_add

Topic: quantum_mechanics   Node: ba0e2e3330a4

Provenance: helper lemma.

For interior concurrence inputs with an unsaturated parallel output, the Schmidt logarithmic loss of the output is the sum of the two input losses.
-/

theorem dv_sp_parallel_schmidt_loss_add (a b : ℝ) (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) (hu : dv_sp_parallel a b < 1) : -Real.log (dv_sp_large_schmidt (dv_sp_parallel a b)) = -Real.log (dv_sp_large_schmidt a) - Real.log (dv_sp_large_schmidt b) := by
  have hbounds : ∀ c ∈ Set.Ioo 0 1, (1 : ℝ) / 2 ≤ dv_sp_large_schmidt c ∧ dv_sp_large_schmidt c ≤ 1 := by
    intro c hc
    have hc0 : 0 ≤ c := le_of_lt hc.1
    have hc1 : c ≤ 1 := le_of_lt hc.2
    have hdiff_nonneg : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - c ^ 2) := Real.sqrt_nonneg _
    have hdiff_le1 : 1 - c ^ 2 ≤ 1 := by nlinarith
    have hsqrt_le : Real.sqrt (1 - c ^ 2) ≤ 1 := by
      have := Real.sqrt_le_sqrt hdiff_le1
      rwa [Real.sqrt_one] at this
    unfold dv_sp_large_schmidt
    constructor
    · linarith
    · linarith
  have ha_bounds := hbounds a ha
  have hb_bounds := hbounds b hb
  set p := dv_sp_large_schmidt a * dv_sp_large_schmidt b with hp_def
  have hp_gt : 1 / 2 < p := by
    rcases le_or_gt p (1 / 2) with hle | hgt
    · exfalso
      have hp_max : max (1 / 2 : ℝ) p = 1 / 2 := max_eq_left hle
      have hpar : dv_sp_parallel a b = 1 := by
        change 2 * Real.sqrt (max (1/2) p * (1 - max (1/2) p)) = 1
        rw [hp_max]
        have : (1/2 : ℝ) * (1 - 1/2) = (1/2)^2 := by ring
        rw [this, Real.sqrt_sq (by linarith)]
        ring
      linarith
    · exact hgt
  have hp_max : max (1 / 2 : ℝ) p = p := max_eq_right (le_of_lt hp_gt)
  have hp_le1 : p ≤ 1 := by
    have : 0 ≤ dv_sp_large_schmidt a := by linarith [ha_bounds.1]
    nlinarith [ha_bounds.2, hb_bounds.2]
  have hpar_eq : dv_sp_parallel a b = 2 * Real.sqrt (p * (1 - p)) := by
    change 2 * Real.sqrt (max (1/2) p * (1 - max (1/2) p)) = 2 * Real.sqrt (p * (1 - p))
    rw [hp_max]
  have hschmidt_eq : dv_sp_large_schmidt (dv_sp_parallel a b) = p := by
    rw [hpar_eq]
    have hp_nonneg : 0 ≤ p := by linarith
    have h1p_nonneg : 0 ≤ 1 - p := by linarith
    have hmul_nonneg : 0 ≤ p * (1 - p) := mul_nonneg hp_nonneg h1p_nonneg
    have hsq : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) := Real.sq_sqrt hmul_nonneg
    have hinner : 1 - (2 * Real.sqrt (p * (1 - p))) ^ 2 = (2 * p - 1) ^ 2 := by
      calc
        1 - (2 * Real.sqrt (p * (1 - p))) ^ 2 = 1 - 4 * (Real.sqrt (p * (1 - p))) ^ 2 := by ring
        _ = 1 - 4 * (p * (1 - p)) := by rw [hsq]
        _ = (2 * p - 1) ^ 2 := by ring
    unfold dv_sp_large_schmidt
    rw [hinner]
    have hsub : 0 ≤ 2 * p - 1 := by linarith
    rw [Real.sqrt_sq hsub]
    ring
  rw [hschmidt_eq, hp_def]
  have hpos_a : dv_sp_large_schmidt a ≠ 0 := by linarith [ha_bounds.1]
  have hpos_b : dv_sp_large_schmidt b ≠ 0 := by linarith [hb_bounds.1]
  rw [Real.log_mul hpos_a hpos_b]
  ring
