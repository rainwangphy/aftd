import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionGrundy

/-!
# three_move_high

Topic: combinatorial_games   Node: c0436938fcaf

Provenance: helper lemma. step towards three_move_excess_preperiod_paper_bound

A position n of the normal-play subtraction game with move set {x, y, z} is high if its Grundy (Sprague-Grundy) value is 2 or 3, i.e. neither losing (0) nor a paired winning position (1).
-/

/-- High position of a three-move subtraction game: Grundy value 2 or 3. -/
def three_move_high (x y z n : ℕ) : Prop := subtraction_grundy {x, y, z} n = 2 ∨ subtraction_grundy {x, y, z} n = 3
