import AFTD.Prelude
import AFTD.Kb.Physics.OddClusterState
import AFTD.Kb.Physics.UniformMeasurementWitness
import AFTD.Kb.Tcs.BooleanAnalysisInstModuleRealBooleanFunc

/-!
# odd_cluster_witness_spectral_gap

Topic: quantum_mechanics   Node: b29dcdb0be1d

Provenance: original. Related work: arXiv:2508.09259

For every n : ℕ and weight function w : Fin 4 → (Fin n → Bool) → ℝ such that uniform_measurement_witness n w is positive semidefinite with linear-map kernel equal to Submodule.span ℝ {odd_cluster_state n}, every nonzero vector v : (Fin n → Bool) → ℝ orthogonal to odd_cluster_state n satisfies 0 < star v ⬝ᵥ Matrix.mulVec (uniform_measurement_witness n w) v.
-/

/-- Strict positivity of the witness expectation value on all states orthogonal to the cluster state. -/
theorem odd_cluster_witness_spectral_gap (n : ℕ) (w : Fin 4 → (Fin n → Bool) → ℝ)
    (hpos : (uniform_measurement_witness n w).PosSemidef)
    (hker : (Matrix.toLin' (uniform_measurement_witness n w)).ker = Submodule.span ℝ {odd_cluster_state n})
    (v : (Fin n → Bool) → ℝ)
    (hperp : star (odd_cluster_state n) ⬝ᵥ v = 0)
    (hne : v ≠ 0) :
    0 < star v ⬝ᵥ Matrix.mulVec (uniform_measurement_witness n w) v := by
  classical
  set M := uniform_measurement_witness n w
  set s := odd_cluster_state n
  have hnonneg : 0 ≤ star v ⬝ᵥ Matrix.mulVec M v := hpos.dotProduct_mulVec_nonneg v
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hvker : v ∈ (Matrix.toLin' M).ker := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    exact (hpos.dotProduct_mulVec_zero_iff v).mp hzero.symm
  rw [hker] at hvker
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvker
  have hdot : c * (star s ⬝ᵥ s) = 0 := by
    have h := hperp
    rw [← hc] at h
    simpa [dotProduct_smul] using h
  have hv0 : v = 0 := by
    rcases mul_eq_zero.mp hdot with hc0 | hs0
    · rw [← hc]
      simp [hc0]
    · have hs : s = 0 := dotProduct_star_self_eq_zero.mp hs0
      rw [← hc, hs, smul_zero]
  exact hne hv0
