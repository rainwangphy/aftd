import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.NumberTheory.NumericalSemigroupFirstLevelOffsets
import AFTD.Kb.Tcs.NumericalSemigroupMultiplicity

/-!
# numerical_semigroup_carry_sum

Topic: elementary_number_theory   Node: 9efc1965ae9c

Provenance: formalization of a published result. Source: arXiv:2612.31370 Section 4

For a numerical semigroup S with multiplicity m and conductor c, let X be the set of offsets g in [1, c) such that m + g is a minimal generator of S strictly below c (the set numerical_semigroup_first_level_offsets S). For each residue t in [1, m), let w(t) be the least element of S congruent to t modulo m. A multiset M of natural numbers is an offset representation of t if every element of M belongs to X and the sum of m + g over g in M equals w(t). Let R be the set of residues t in [1, m) admitting at least one offset representation, and for t in R let s_t be the minimum sum of M over all offset representations M of t. The carry sum numerical_semigroup_carry_sum S is the sum over t in R of the floor of s_t / m.
-/

/-- The carry sum Ω of least-offset representations over wrap residues R. -/
noncomputable def numerical_semigroup_carry_sum (S : NumericalSemigroup) : ℕ := open scoped Classical in
  let m := numerical_semigroup_multiplicity S
  let X := numerical_semigroup_first_level_offsets S
  let w (t : ℕ) : ℕ := sInf {s ∈ (S.toAddSubmonoid : Set ℕ) | s % m = t % m}
  let is_rep (t : ℕ) (M : Multiset ℕ) : Prop :=
    (∀ g ∈ M, g ∈ X) ∧ M.sum + M.card * m = w t
  let min_offset (t : ℕ) : ℕ :=
    sInf {s : ℕ | ∃ M : Multiset ℕ, is_rep t M ∧ M.sum = s}
  let R : Finset ℕ :=
    (Finset.Ico 1 m).filter (fun t => ∃ M : Multiset ℕ, is_rep t M)
  ∑ t ∈ R, (min_offset t / m)
