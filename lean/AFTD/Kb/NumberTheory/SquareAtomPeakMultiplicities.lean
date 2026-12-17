import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum

/-!
# square_atom_peak_multiplicities

Topic: elementary_number_theory   Node: e64e2fdc741f

Provenance: original. Related work: arXiv:2610.16562

Given natural numbers m and L, the set of maximum point multiplicities achieved by minimal zero-sum multisets of length L in [-m, m]^2.
-/

/-- The set of largest multiplicities of a point among minimal zero-sum multisets of length L in [-m,m]^2. -/
def square_atom_peak_multiplicities (m L : ℕ) : Set ℕ :=
  { s.toFinset.sup s.count | (s : Multiset (ℤ × ℤ))
    (_ : multiset_is_minimal_zero_sum s)
    (_ : ∀ v ∈ s, v ∈ int_box_two m)
    (_ : s.card = L) }
