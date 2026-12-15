import AFTD.Prelude
import AFTD.Kb.NumberTheory.BinaryDigitSum

/-!
# cradle_unit_mass

Topic: classical_mechanics   Node: f05e94d0f28f

Provenance: helper lemma. step towards perfect_cradle_integer_mass_attained

The integer mass m_i = C(2i,i)·C(2(n−i),n−i) / 2^{s₂(n)} of the dispersionless (unit-gap) cradle at site i.
-/

/-- Integer mass of the unit-gap cradle: central-binomial product divided by 2^{binary_digit_sum n}. -/
def cradle_unit_mass (n i : ℕ) : ℕ := Nat.centralBinom i * Nat.centralBinom (n - i) / 2 ^ binary_digit_sum n
