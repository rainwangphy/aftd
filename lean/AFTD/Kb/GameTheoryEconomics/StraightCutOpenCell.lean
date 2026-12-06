import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.StraightLine

/-!
# straight_cut_open_cell

Topic: fair_division   Node: 9f3b7a62b65b

Provenance: formalization of a published result. Source: Rishi Advani and Abolfazl Asudeh, Splitting Planar Necklaces with Few Straight Cuts, arXiv:2610.27956, sections 1.1 and 5, arrangement cells.

For an indexed family of m real affine straight-line cuts and a Boolean side for each, this is the open sign cell consisting of all plane points strictly on the chosen side of every line. True chooses positive and false chooses negative; the cell can be empty.
-/

def straight_cut_open_cell {m : ℕ} (L : Fin m → StraightLine)
    (s : Fin m → Bool) : Set (ℝ × ℝ) := {p | ∀ j, if s j then 0 < (L j).cut p else (L j).cut p < 0}
