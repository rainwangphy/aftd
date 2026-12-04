import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NPositions
import AFTD.Kb.GameTheoryEconomics.PPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositionsEqIffCompl
import AFTD.Kb.Tcs.Order

/-!
# subtraction_partition_P_N_iff_eq_add

Topic: combinatorial_games   Node: d3b8f79e97a4

Provenance: formalization of a published result. Source: arXiv:2612.03458 Theorem 2.2

Let n be a natural number, S ⊆ (Fin n → ℕ) with 0 ∉ S (that is, ∀ s ∈ S, s ≠ 0), and let A and B be complementary subsets of Fin n → ℕ (that is, IsCompl A B). Then in the subtraction game with move set S, A = P_positions S and B = N_positions S if and only if B = A + S.
-/

open scoped Pointwise in
/-- Theorem 2.2: A and B are the P- and N-positions iff B = A + S. -/
theorem subtraction_partition_P_N_iff_eq_add {n : ℕ}
    (S : Set (Fin n → ℕ)) (hS : ∀ s ∈ S, s ≠ 0)
    (A B : Set (Fin n → ℕ)) (hAB : IsCompl A B) :
    (A = P_positions S ∧ B = N_positions S) ↔ B = A + S := by
  constructor
  · rintro ⟨hA, hB⟩
    have hcompl : Aᶜ = A + S := (subtraction_P_positions_eq_iff_compl S hS A).mp hA.symm
    calc
      B = Aᶜ := hAB.symm.eq_compl
      _ = A + S := hcompl
  · intro hB
    have hAcompl : Aᶜ = A + S := by
      calc
        Aᶜ = B := (hAB.symm.eq_compl).symm
        _ = A + S := hB
    have hA : P_positions S = A := (subtraction_P_positions_eq_iff_compl S hS A).mpr hAcompl
    refine ⟨hA.symm, ?_⟩
    rw [N_positions]
    calc
      B = Aᶜ := hAB.symm.eq_compl
      _ = (P_positions S)ᶜ := by rw [hA]
