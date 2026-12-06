import AFTD.Prelude
import AFTD.Kb.Physics.OddClusterState
import AFTD.Kb.Physics.UniformMeasurementWitness
import AFTD.Kb.Tcs.BooleanAnalysisInstModuleRealBooleanFunc

/-!
# odd_cluster_witness_kernel_zero_energy

Topic: quantum_mechanics   Node: 92733a8ba3ac

Provenance: original. Related work: arXiv:2508.09259

For every n : ℕ and weight function w : Fin 4 → (Fin n → Bool) → ℝ, if the kernel of the linear map of uniform_measurement_witness n w equals Submodule.span ℝ {odd_cluster_state n}, then Matrix.mulVec (uniform_measurement_witness n w) (odd_cluster_state n) = 0.
-/

/-- The ideal cluster state is in the kernel and has zero energy under the witness. -/
theorem odd_cluster_witness_kernel_zero_energy (n : ℕ) (w : Fin 4 → (Fin n → Bool) → ℝ)
    (hker : (Matrix.toLin' (uniform_measurement_witness n w)).ker = Submodule.span ℝ {odd_cluster_state n}) :
    Matrix.mulVec (uniform_measurement_witness n w) (odd_cluster_state n) = 0 := by
  have hv : odd_cluster_state n ∈ (Matrix.toLin' (uniform_measurement_witness n w)).ker := by
    rw [hker]
    exact Submodule.subset_span (by simp)
  have h := (LinearMap.mem_ker).mp hv
  rwa [Matrix.toLin'_apply] at h
