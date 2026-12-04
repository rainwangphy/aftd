import AFTD.Prelude

/-!
# unit_fraction_equation

Topic: combinatorics   Node: 5fedc939e381

Provenance: formalization of a published result. Source: arXiv:2612.02949 Section 1 -- Off-diagonal Rado numbers for equations with unit fractions

For a natural number l, unit_fraction_equation l x is the proposition that the sum of the reciprocals of the first l elements of x (as rational numbers) equals the reciprocal of the last element of x, representing the equation U_l: 1/x_1 + ... + 1/x_l = 1/x_{l+1}.
-/

/-- The unit-fraction equation U_l: 1/x_1 + ... + 1/x_l = 1/x_{l+1} on l + 1 positive integers. -/
def unit_fraction_equation (l : ℕ) (x : Fin (l + 1) → ℕ) : Prop := (∑ i : Fin l, (1 : ℚ) / (x (Fin.castSucc i) : ℚ)) = (1 : ℚ) / (x (Fin.last l) : ℚ)
