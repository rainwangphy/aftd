import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionGrundy

/-!
# three_move_phase_one

Topic: combinatorial_games   Node: 8b7f20173287

Provenance: helper lemma. step towards three_move_excess_preperiod_paper_bound

A high position n of the three-move subtraction game has phase one when its high Grundy value and the Boolean colour c(n) = 1 - [g(n - y) = 0] disagree, i.e. either g(n) = 2 and g(n - y) ≠ 0, or g(n) = 3 and g(n - y) = 0. (Phase one is the paper's φ(n) = (b(n) - 2) xor c(n) = 1.)
-/

/-- Phase-one high position: (b(n)-2) xor c(n) = 1, spelled out via g(n-y). -/
def three_move_phase_one (x y z n : ℕ) : Prop := (subtraction_grundy {x, y, z} n = 2 ∧ subtraction_grundy {x, y, z} (n - y) ≠ 0) ∨
  (subtraction_grundy {x, y, z} n = 3 ∧ subtraction_grundy {x, y, z} (n - y) = 0)
