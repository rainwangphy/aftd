import AFTD.Prelude

/-!
# linear_equation

Topic: combinatorics   Node: ec37ab464c50

Provenance: formalization of a published result. Source: arXiv:2612.02949 Section 1 -- Off-diagonal Rado numbers for equations with unit fractions

For a natural number k, linear_equation k x is the proposition that the sum of the first k elements of x equals the last element of x, representing the equation L_k: x_1 + ... + x_k = x_{k+1}.
-/

/-- The linear equation L_k: x_1 + ... + x_k = x_{k+1} on k + 1 positive integers. -/
def linear_equation (k : ℕ) (x : Fin (k + 1) → ℕ) : Prop := (∑ i : Fin k, x (Fin.castSucc i)) = x (Fin.last k)
