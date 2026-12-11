import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositionsEqIffCompl
import AFTD.Kb.GameTheoryEconomics.SubtractionGameLosingSetDisjointAdd
import AFTD.Kb.GameTheoryEconomics.SubtractionGameComplLosingSetSubsetAdd
import AFTD.Kb.GameTheoryEconomics.SubtractionGameLosingSetOfComplEqAdd

/-!
# subtraction_game_criterion_for_losing_set

Topic: combinatorial_games   Node: eae063d77951

Provenance: formalization of a published result. Source: arXiv:2612.10523, Lemma 2.1

In a normal-play subtraction game on h ≥ 1 heaps with a finite subtraction set S ⊆ ℕ^h \ {0}, a subset A ⊆ ℕ^h is equal to the set of losing positions (P-positions) if and only if the complement of A equals A + S.
-/

open scoped Pointwise in
/-- Criterion for the losing set of a normal-play subtraction game on h heaps. -/
theorem subtraction_game_criterion_for_losing_set {h : ℕ} (_hh : 1 ≤ h)
    (S : Set (Fin h → ℕ)) (_hS_fin : S.Finite) (hS : ∀ s ∈ S, s ≠ 0)
    (A : Set (Fin h → ℕ)) :
    A = P_positions S ↔ Aᶜ = A + S := by
  rw [eq_comm]
  exact subtraction_P_positions_eq_iff_compl S hS A
