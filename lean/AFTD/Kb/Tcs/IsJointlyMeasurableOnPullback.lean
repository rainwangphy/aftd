import AFTD.Prelude
import AFTD.Kb.Tcs.IsJointlyMeasurableOn

/-!
# is_jointly_measurable_on_pullback

Topic: quantum   Node: deea58a40a40

Provenance: formalization of a published result. Source: scout/2610-37347-measurement-incompatibility-and-noiseless-quantum-codes.md:124

If a family of k measurements M' on C^D is jointly measurable on 1, and W : C^D → C^d is an isometry matrix with W† W = 1 such that W† M'_j W = M_j for all j, then the compressed family M on C^d is also jointly measurable on 1.
-/

open scoped Matrix in
/-- Isometry pullback preserves joint measurability on the identity operator. -/
theorem is_jointly_measurable_on_pullback {d D k : ℕ}
    (M : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (M' : Fin k → Matrix (Fin D) (Fin D) ℂ)
    (W : Matrix (Fin D) (Fin d) ℂ) (hW : Wᴴ * W = 1)
    (hMW : ∀ j, Wᴴ * M' j * W = M j)
    (hjm : is_jointly_measurable_on M' 1) :
    is_jointly_measurable_on M 1 := by
  rcases hjm with ⟨G, hG_pos, hG_sum, hG_marg⟩
  refine ⟨fun s => Wᴴ * G s * W, ?_, ?_, ?_⟩
  · intro s
    exact @Matrix.PosSemidef.conjTranspose_mul_mul_same (Fin d) (Fin D) ℂ _ Complex.partialOrder _ _ _ _ (hG_pos s) W
  · rw [← Matrix.sum_mul, ← Matrix.mul_sum, hG_sum, Matrix.mul_one, hW]
  · intro j
    have h_ite : ∀ s, (if s j = true then Wᴴ * G s * W else 0) = Wᴴ * (if s j = true then G s else 0) * W := by
      intro s
      split_ifs <;> simp
    simp_rw [h_ite]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hG_marg j]
    simp [hMW j]
