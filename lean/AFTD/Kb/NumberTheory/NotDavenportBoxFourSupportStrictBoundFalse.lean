import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.DavenportBoxFourSupportStrictBound

/-!
# not_davenport_box_four_support_strict_bound_false

Topic: elementary_number_theory   Node: c144ce2097ce

Provenance: original. Related work: refutes `davenport_box_four_support_strict_bound_false`

The statement `davenport_box_four_support_strict_bound_false` is false: The proved universal strict bound davenport_box_four_support_strict_bound applies to every multiset under exactly these hypotheses.
-/

theorem not_davenport_box_four_support_strict_bound_false : ¬ (¬ (∀ (m : ℕ), 2 ≤ m → ∀ (s : Multiset (ℤ × ℤ)),
      multiset_is_minimal_zero_sum s → (∀ v ∈ s, v ∈ int_box_two m) →
      s.toFinset.card = 4 → s.card ≤ 4 * m ^ 2 - nat_least_prime_not_dvd m - 1)) := by
  intro h
  exact h davenport_box_four_support_strict_bound
