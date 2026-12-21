import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.MooresNimMoves

/-!
# MooresNim

Topic: combinatorial_games   Node: 9b6d9d32958e

Provenance: formalization of a published result. Source: arXiv:2612.25516 Section 4

Moore's Nim on n piles with move bound k as an impartial game.
-/

/-- Moore's Nim on n piles with move bound k as an impartial game. -/
def MooresNim (n k : ℕ) : ImpartialGame (Fin n → ℕ) where
  moves := moores_nim_moves n k
  wf := by
    apply Subrelation.wf (r := InvImage (· < ·) (fun (x : Fin n → ℕ) => ∑ i, x i))
    · intro a b h
      obtain ⟨hle, hcard, _⟩ := h
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      dsimp [InvImage]
      exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩
    · exact InvImage.wf (fun (x : Fin n → ℕ) => ∑ i, x i) Nat.lt_wfRel.wf
