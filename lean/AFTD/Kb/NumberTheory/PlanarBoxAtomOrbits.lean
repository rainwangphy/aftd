import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.MultisetSquareOrbit
import AFTD.Kb.NumberTheory.IntBoxTwo

/-!
# planar_box_atom_orbits

Topic: elementary_number_theory   Node: 82e7bb97921d

Provenance: original. Related work: arXiv:2610.16562

Given natural numbers m and s, and an integer deficit d, the set of all orbits o : Finset (Multiset (ℤ × ℤ)) such that o = multiset_square_orbit S for some multiset S of integer vectors in int_box_two m that is a minimal zero-sum multiset with integer length (S.card : ℤ) = 4 * (m : ℤ)^2 - d and support size S.toFinset.card = s.
-/

/-- The set of square-symmetry orbits of minimal zero-sum multisets of length 4m² - d and support size s in [[-m, m]]². -/
def planar_box_atom_orbits (m : ℕ) (d : ℤ) (s : ℕ) : Set (Finset (Multiset (ℤ × ℤ))) :=
  { o | ∃ S : Multiset (ℤ × ℤ),
    (∀ v ∈ S, v ∈ int_box_two m) ∧
    multiset_is_minimal_zero_sum S ∧
    (S.card : ℤ) = 4 * (m : ℤ)^2 - d ∧
    S.toFinset.card = s ∧
    o = multiset_square_orbit S }
