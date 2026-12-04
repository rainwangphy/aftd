import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionGameFamily
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff
import AFTD.Kb.GameTheoryEconomics.ZeroMemPPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositionsEqIffCompl
import AFTD.Kb.GameTheoryEconomics.SubtractionMaxSetPrescribedPPositions
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# subtraction_min_set_of_diff_inter_eq_zero

Topic: combinatorial_games   Node: af85959d2af4

Provenance: formalization of a published result. Source: arXiv:2612.03786, Theorem 3.1

Let n be a natural number, S ⊆ (Fin n → ℕ) a subtraction set avoiding 0, and W = P_positions S. If the intersection of the subtraction difference subtraction_diff S ((subtraction_diff W W)ᶜ) with W equals {0}, then S is the minimum element (IsLeast) of subtraction_game_family W with respect to set inclusion.
-/

/-- A subtraction set S with P-positions W is minimum in the family if (S - M) ∩ W = {0}, where M = (W - W)ᶜ. -/
theorem subtraction_min_set_of_diff_inter_eq_zero {n : ℕ}
    (S : Set (Fin n → ℕ)) (hS_ne : ∀ s ∈ S, s ≠ 0)
    (W : Set (Fin n → ℕ)) (hW : P_positions S = W)
    (h_inter : subtraction_diff S ((subtraction_diff W W)ᶜ) ∩ W = {0}) :
    IsLeast (subtraction_game_family W) S := by
  refine ⟨⟨hS_ne, hW⟩, ?_⟩
  intro T hT
  obtain ⟨hT_ne, hT_P⟩ := hT
  intro s hs
  have h0W : (0 : Fin n → ℕ) ∈ W := hW ▸ zero_mem_P_positions S
  have hsWcompl : s ∈ Wᶜ := by
    rw [(subtraction_P_positions_eq_iff_compl S hS_ne W).mp hW]
    exact Set.mem_add.mpr ⟨0, h0W, s, hs, zero_add s⟩
  have hcomplT := (subtraction_P_positions_eq_iff_compl T hT_ne W).mp hT_P
  obtain ⟨w, hwW, t, htT, hwt⟩ := Set.mem_add.mp (hcomplT ▸ hsWcompl)
  have hTM : T ⊆ (subtraction_diff W W)ᶜ :=
    (subtraction_max_set_prescribed_p_positions W ⟨T, hT_ne, hT_P⟩).2.2 T hT_ne hT_P
  have hwS : w ∈ subtraction_diff S ((subtraction_diff W W)ᶜ) :=
    ⟨s, hs, t, hTM htT, hwt.symm⟩
  have hwinter : w ∈ subtraction_diff S ((subtraction_diff W W)ᶜ) ∩ W := ⟨hwS, hwW⟩
  rw [h_inter] at hwinter
  have hw0 : w = 0 := Set.mem_singleton_iff.mp hwinter
  have hst : s = t := by rw [← hwt, hw0, zero_add]
  rw [hst]
  exact htT
