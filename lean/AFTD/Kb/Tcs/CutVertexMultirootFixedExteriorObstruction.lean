import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cut_vertex_multiroot_fixed_exterior_obstruction

Topic: graphs   Node: 697a584fced5

Provenance: helper lemma. Arithmetic certificate associated with experiment 49061 and the abandoned fixed-exterior reduction for arXiv:2612.00029, Conjecture 1.

For every natural t at least seven, the cubic expression 3t^3+9t^2+12t+2 is strictly below each of 4t^3+4t^2+5t+2 and 4t^3+5t^2+6t+2. This is the arithmetic comparison suggested by the fixed-exterior block replacement obstruction.
-/

theorem cut_vertex_multiroot_fixed_exterior_obstruction (t : ℕ) (ht : 7 ≤ t) :
    3*t^3+9*t^2+12*t+2 < 4*t^3+4*t^2+5*t+2 ∧
    3*t^3+9*t^2+12*t+2 < 4*t^3+5*t^2+6*t+2 := by
  have tpos : 0 < t := by omega
  have quad : 5*t+7 < t^2 := by nlinarith
  have cub := Nat.mul_lt_mul_of_pos_left quad tpos
  constructor <;> nlinarith
