import AFTD.Prelude
import AFTD.Kb.Tcs.TriorthogonalCodeMinLength
import AFTD.Kb.Tcs.TriorthogonalZDistance
import AFTD.Kb.Tcs.IsTriorthogonalMatrix

/-!
# triorthogonal_code_min_length_one_one_le_one

Topic: information   Node: 8fe1376c481d

Provenance: helper lemma. folklore

The minimum block length of a binary triorthogonal code with 1 logical qubit and Z-distance at least 1 is at most 1, witnessed by the 1 by 1 identity matrix with zero checks.
-/

/-- Sanity check: the minimum length of a binary triorthogonal code with k = 1 and d_Z = 1 is at most 1. -/
theorem triorthogonal_code_min_length_one_one_le_one :
    triorthogonal_code_min_length 1 1 ≤ 1 := by
  dsimp [triorthogonal_code_min_length]
  apply Nat.sInf_le
  refine ⟨0, (0 : Matrix (Fin 0) (Fin 1) (ZMod 2)), (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)), ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i j hij
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i =>
        cases j with
        | inl j => exact Fin.elim0 j
        | inr j =>
          have : i = j := Subsingleton.elim i j
          subst this
          exact False.elim (hij rfl)
    · intro i j l hij hil hjl
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i =>
        cases j with
        | inl j => exact Fin.elim0 j
        | inr j =>
          have : i = j := Subsingleton.elim i j
          subst this
          exact False.elim (hij rfl)
  · intro i
    exact Fin.elim0 i
  · intro j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp
  · dsimp [triorthogonal_z_distance]
    apply le_csInf
    · apply Set.Nonempty.image
      use fun _ => 1
      constructor
      · ext i; exact Fin.elim0 i
      · intro h
        have h0 : Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) (fun _ => 1) 0 = 0 := by rw [h]; rfl
        dsimp [Matrix.mulVec, dotProduct] at h0
        simp at h0
    · rintro b ⟨z, hz, rfl⟩
      have hzne : z ≠ 0 := by
        intro hz0
        have : Matrix.mulVec (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) z = 0 := by rw [hz0, Matrix.mulVec_zero]
        exact hz.2 this
      have hnorm : hammingNorm z ≠ 0 := by
        intro h
        exact hzne (hammingNorm_eq_zero.mp h)
      exact Nat.one_le_iff_ne_zero.mpr hnorm
