import AFTD.Prelude
import AFTD.Kb.Tcs.IsMaximallyEntangled

/-!
# is_maximally_entangled_local_unitary

Topic: quantum   Node: 8a60e7f1679a

Provenance: helper lemma. arXiv:2612.09574 "Maximally entangled states are non-displaceable in prime-power local dimensions", Lemma 6.1

Applying a tensor product of local unitary matrices w1 ⊗ w2 to a maximally entangled state B on d × d yields a maximally entangled state.
-/

open scoped Kronecker Matrix in
/-- Applying a product of local unitary gates preserves maximal entanglement. -/
theorem is_maximally_entangled_local_unitary {d : Type*} [Fintype d] [DecidableEq d]
    (w1 w2 : Matrix d d ℂ) (hw1 : w1 ∈ Matrix.unitaryGroup d ℂ) (hw2 : w2 ∈ Matrix.unitaryGroup d ℂ)
    (B : d × d → ℂ) (hB : is_maximally_entangled B) :
    is_maximally_entangled ((w1 ⊗ₖ w2) *ᵥ B) := by
  set V : Matrix d d ℂ := Matrix.of (fun i j => B (i,j)) with hVdef
  set W : Matrix d d ℂ := Matrix.of (fun i j => ((w1 ⊗ₖ w2) *ᵥ B) (i,j)) with hWdef
  have hV : V * Vᴴ = (1 / (Fintype.card d : ℂ)) • 1 := by
    rw [hVdef]
    have e : (Matrix.of fun i j => B (i,j)) * (Matrix.of fun i j => B (i,j))ᴴ
        = Matrix.of (fun i i' => ∑ j, B (i,j) * star (B (i',j))) := by
      ext i i'; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [e]
    exact hB
  have hW : W = w1 * V * w2ᵀ := by
    rw [hWdef, hVdef]
    ext i j
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  have hw2t : w2ᵀ ∈ Matrix.unitaryGroup d ℂ := by
    rw [Matrix.transpose_mem_unitaryGroup_iff]; exact hw2
  have h2 : w2ᵀ * (w2ᵀ)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hw2t
  have h1 : w1 * w1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hw1
  change is_maximally_entangled (fun ij : d × d => W ij.1 ij.2)
  rw [is_maximally_entangled]
  have key : Matrix.of (fun i i' : d => ∑ j, W i j * star (W i' j)) = W * Wᴴ := by
    ext i i'; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [key, hW]
  have step : w1 * V * w2ᵀ * (w1 * V * w2ᵀ)ᴴ = w1 * V * (w2ᵀ * (w2ᵀ)ᴴ) * Vᴴ * w1ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    noncomm_ring
  have step2 : w1 * V * (w2ᵀ * (w2ᵀ)ᴴ) * Vᴴ * w1ᴴ = w1 * (V * Vᴴ) * w1ᴴ := by
    rw [h2, mul_one]
    noncomm_ring
  rw [step, step2, hV, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]
