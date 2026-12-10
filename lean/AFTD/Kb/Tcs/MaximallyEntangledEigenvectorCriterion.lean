import AFTD.Prelude
import AFTD.Kb.Tcs.IsMaximallyEntangled
import AFTD.Kb.Tcs.IsMaximallyEntangledPhase
import AFTD.Kb.Tcs.IsMaximallyEntangledLocalUnitary

/-!
# maximally_entangled_eigenvector_criterion

Topic: quantum   Node: 5b54cf0a3bce

Provenance: formalization of a published result. Source: arXiv:2612.09574 "Maximally entangled states are non-displaceable in prime-power local dimensions", Lemma 6.1

Let d be a finite type. Suppose a bipartite unitary operator U on ℂ^(d × d) is factorized as U = (u1 ⊗ u2) * A * (v1 ⊗ v2), where u1, u2, v1, v2 are local unitaries on ℂ^d and A is a unitary matrix on ℂ^(d × d). If A has an eigenvector B that is maximally entangled, with eigenvalue c of unit modulus (c * star c = 1), then there exists a maximally entangled state ψ on d × d such that U *ᵥ ψ is also maximally entangled.
-/

open scoped Kronecker Matrix in
/-- Maximally entangled eigenvector criterion: if A has a maximally entangled eigenvector, then U = (u1 ⊗ u2) A (v1 ⊗ v2) maps some maximally entangled state to another maximally entangled state. -/
theorem maximally_entangled_eigenvector_criterion
    {d : Type*} [Fintype d] [DecidableEq d]
    (u1 u2 v1 v2 : Matrix d d ℂ)
    (hu1 : u1 ∈ Matrix.unitaryGroup d ℂ) (hu2 : u2 ∈ Matrix.unitaryGroup d ℂ)
    (hv1 : v1 ∈ Matrix.unitaryGroup d ℂ) (hv2 : v2 ∈ Matrix.unitaryGroup d ℂ)
    (A : Matrix (d × d) (d × d) ℂ) (hA : A ∈ Matrix.unitaryGroup (d × d) ℂ)
    (U : Matrix (d × d) (d × d) ℂ)
    (hU : U = (u1 ⊗ₖ u2) * A * (v1 ⊗ₖ v2))
    (B : d × d → ℂ) (hB : is_maximally_entangled B)
    (c : ℂ) (hc : c * star c = 1) (heig : A *ᵥ B = c • B) :
    ∃ ψ : d × d → ℂ, is_maximally_entangled ψ ∧ is_maximally_entangled (U *ᵥ ψ) := by
  have hstar_unitary : ∀ w : Matrix d d ℂ, w ∈ Matrix.unitaryGroup d ℂ →
      star w ∈ Matrix.unitaryGroup d ℂ := by
    intro w hw
    rw [Matrix.mem_unitaryGroup_iff] at hw ⊢
    simp only [star_star]
    rw [← Matrix.inv_eq_right_inv hw]
    exact Matrix.nonsing_inv_mul w (Matrix.isUnit_det_of_right_inverse hw)
  have hsv1 : star v1 ∈ Matrix.unitaryGroup d ℂ := hstar_unitary v1 hv1
  have hsv2 : star v2 ∈ Matrix.unitaryGroup d ℂ := hstar_unitary v2 hv2
  refine ⟨(star v1 ⊗ₖ star v2) *ᵥ B, ?_, ?_⟩
  · exact is_maximally_entangled_local_unitary (star v1) (star v2) hsv1 hsv2 B hB
  · have hstep : ((u1 ⊗ₖ u2) * A * (v1 ⊗ₖ v2)) *ᵥ ((star v1 ⊗ₖ star v2) *ᵥ B)
        = c • ((u1 ⊗ₖ u2) *ᵥ B) := by
      have hback : (v1 ⊗ₖ v2) *ᵥ ((star v1 ⊗ₖ star v2) *ᵥ B) = B := by
        rw [Matrix.mulVec_mulVec]
        have h1 : v1 * star v1 = 1 := (Matrix.mem_unitaryGroup_iff).mp hv1
        have h2 : v2 * star v2 = 1 := (Matrix.mem_unitaryGroup_iff).mp hv2
        have hone : v1 ⊗ₖ v2 * (star v1 ⊗ₖ star v2) = 1 := by
          rw [← Matrix.mul_kronecker_mul, h1, h2, Matrix.one_kronecker_one]
        rw [hone, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hback, heig, Matrix.mulVec_smul]
    rw [hU, hstep]
    exact is_maximally_entangled_phase ((u1 ⊗ₖ u2) *ᵥ B)
      (is_maximally_entangled_local_unitary u1 u2 hu1 hu2 B hB) c hc
