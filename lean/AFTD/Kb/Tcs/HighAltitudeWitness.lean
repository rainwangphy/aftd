import AFTD.Prelude

/-!
# high_altitude_witness

Topic: combinatorics   Node: 4b1bb01b858b

Provenance: formalization of a published result. Source: arXiv:2612.03291 Definition 3.1

Time s < t witnesses step t in a walk u if u(t) = u(s) + 1 and the sum of u(i) - u(s) over s <= i < t equals -1.
-/

/-- Time s witnesses step t in the high-altitude game. -/
def high_altitude_witness (u : ℕ → ℤ) (s t : ℕ) : Prop := s < t ∧ u t = u s + 1 ∧ ∑ i ∈ Finset.Ico s t, (u i - u s) = -1
