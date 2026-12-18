import AFTD.Prelude
import AFTD.Kb.Physics.IsPinnedUnitGapSymmetricSpringChain
import AFTD.Kb.Physics.ThreeMassSpringChainPencilDet
import AFTD.Kb.Physics.SpringChainStiffness

/-!
# pinned_unit_gap_chain_two_one_exists

Topic: classical_mechanics   Node: 6addcc2164c2

Provenance: original. Related work: OP-3949

There exist masses m : Fin 3 → ℝ and springs k : Fin 2 → ℝ that form a pinned unit-gap symmetric spring chain with n = 2 and b = 1.
-/

/-- Existence of a pinned unit-gap symmetric spring chain on 3 masses (n = 2) with pinning b = 1. -/
theorem pinned_unit_gap_chain_two_one_exists :
    ∃ (m : Fin 3 → ℝ) (k : Fin 2 → ℝ), is_pinned_unit_gap_symmetric_spring_chain 2 1 m k := by
  use ![5, 6, 5], ![15, 15]
  dsimp [is_pinned_unit_gap_symmetric_spring_chain]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (0 : ℝ) < 5; norm_num
    · change (0 : ℝ) < 6; norm_num
    · change (0 : ℝ) < 5; norm_num
  · intro i
    fin_cases i
    · change (0 : ℝ) < 15; norm_num
    · change (0 : ℝ) < 15; norm_num
  · intro i
    fin_cases i
    · change (5 : ℝ) = 5; rfl
    · change (6 : ℝ) = 6; rfl
    · change (5 : ℝ) = 5; rfl
  · intro i
    fin_cases i
    · change (15 : ℝ) = 15; rfl
    · change (15 : ℝ) = 15; rfl
  · use ![1, 2, 3]
    refine ⟨by norm_num, ?_, ?_⟩
    · intro j
      fin_cases j
      · change (spring_chain_stiffness ![15, 15] + (↑(1 : ℕ) : ℝ) ^ 2 • Matrix.diagonal ![5, 6, 5] -
            (1 : ℝ) ^ 2 • Matrix.diagonal ![5, 6, 5]).det = 0
        have hcast : (↑(1 : ℕ) : ℝ) = 1 := by norm_num
        rw [hcast]
        have h : spring_chain_stiffness (![15, 15] : Fin 2 → ℝ) +
              (1 : ℝ) ^ 2 • Matrix.diagonal (![5, 6, 5] : Fin 3 → ℝ) -
              (1 : ℝ) ^ 2 • Matrix.diagonal (![5, 6, 5] : Fin 3 → ℝ) =
            spring_chain_stiffness ![15, 15] - (0 : ℝ) • Matrix.diagonal ![5, 6, 5] := by module
        rw [h, three_mass_spring_chain_pencil_det]
        norm_num
      · change (spring_chain_stiffness ![15, 15] + (↑(1 : ℕ) : ℝ) ^ 2 • Matrix.diagonal ![5, 6, 5] -
            (2 : ℝ) ^ 2 • Matrix.diagonal ![5, 6, 5]).det = 0
        have hcast : (↑(1 : ℕ) : ℝ) = 1 := by norm_num
        rw [hcast]
        have h : spring_chain_stiffness (![15, 15] : Fin 2 → ℝ) +
              (1 : ℝ) ^ 2 • Matrix.diagonal (![5, 6, 5] : Fin 3 → ℝ) -
              (2 : ℝ) ^ 2 • Matrix.diagonal (![5, 6, 5] : Fin 3 → ℝ) =
            spring_chain_stiffness ![15, 15] - (3 : ℝ) • Matrix.diagonal ![5, 6, 5] := by module
        rw [h, three_mass_spring_chain_pencil_det]
        have hm2 : (![5, 6, 5] : Fin 3 → ℝ) 2 = 5 := rfl
        rw [hm2]
        norm_num
      · change (spring_chain_stiffness ![15, 15] + (↑(1 : ℕ) : ℝ) ^ 2 • Matrix.diagonal ![5, 6, 5] -
            (3 : ℝ) ^ 2 • Matrix.diagonal ![5, 6, 5]).det = 0
        have hcast : (↑(1 : ℕ) : ℝ) = 1 := by norm_num
        rw [hcast]
        have h : spring_chain_stiffness (![15, 15] : Fin 2 → ℝ) +
              (1 : ℝ) ^ 2 • Matrix.diagonal (![5, 6, 5] : Fin 3 → ℝ) -
              (3 : ℝ) ^ 2 • Matrix.diagonal (![5, 6, 5] : Fin 3 → ℝ) =
            spring_chain_stiffness ![15, 15] - (8 : ℝ) • Matrix.diagonal ![5, 6, 5] := by module
        rw [h, three_mass_spring_chain_pencil_det]
        have hm2 : (![5, 6, 5] : Fin 3 → ℝ) 2 = 5 := rfl
        rw [hm2]
        norm_num
    · intro j
      fin_cases j
      · use 1
        refine ⟨odd_one, fun _ => rfl, ?_⟩
        dsimp
        norm_num
      · use 1
        refine ⟨odd_one, fun h => ?_, ?_⟩
        · revert h; decide
        · dsimp
          norm_num
