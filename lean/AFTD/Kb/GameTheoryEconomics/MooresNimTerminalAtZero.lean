import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MooresNim
import AFTD.Kb.GameTheoryEconomics.MooresNimMoves
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# moores_nim_terminal_at_zero

Topic: combinatorial_games   Node: 11207c9b0cf1

Provenance: formalization of a published result. Source: arXiv:2612.25516 Section 4

In Moore's Nim, the position with all pile sizes equal to 0 has no legal moves.
-/

/-- The all-zero position in Moore's Nim has no legal moves. -/
theorem moores_nim_terminal_at_zero (n k : ℕ) (x : Fin n → ℕ) (hx : ∀ i, x i = 0) :
    ¬ ∃ y, (MooresNim n k).moves x y := by
  rintro ⟨y, hy⟩
  change moores_nim_moves n k x y at hy
  rcases hy with ⟨hle, hcard, _⟩
  have hpos : 0 < (Finset.univ.filter (fun i => y i < x i)).card := by omega
  have hn : (Finset.univ.filter (fun i => y i < x i)).Nonempty := Finset.card_pos.mp hpos
  obtain ⟨i, hi⟩ := hn
  have hi_lt : y i < x i := (Finset.mem_filter.mp hi).2
  have hxi := hx i
  omega
