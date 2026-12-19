import AFTD.Prelude

/-!
# canonicalCount

Topic: elementary_number_theory   Node: bcb84d06ed6c

Provenance: formalization of a published result. Source: arXiv:2612.28014 Proposition 3.1 (8)-(13)

The function canonicalCount takes parameters p, q : ℕ and two lists of natural numbers g, h : List ℕ, returning an integer in ℤ. It is defined by well-founded recursion with integer arithmetic by: canonicalCount p q [] [] = 1; canonicalCount p q (0 :: g') h = (canonicalCount p q g' h) ^ p; canonicalCount p q [] (0 :: h') = (canonicalCount p q [] h') ^ q; canonicalCount p q ((x + 1) :: g') (0 :: h') = (canonicalCount p q ((x + 1) :: g') h') ^ q; canonicalCount p q ((x + 1) :: g') [] = p * canonicalCount p q (x :: g') []; canonicalCount p q [] ((y + 1) :: h') = q * canonicalCount p q [] (y :: h'); and canonicalCount p q ((x + 1) :: g') ((y + 1) :: h') = p * canonicalCount p q (x :: g') ((y + 1) :: h') + q * canonicalCount p q ((x + 1) :: g') (y :: h') - (p * q : ℤ) * canonicalCount p q (x :: g') (y :: h').
-/

/-- Canonical configuration count for two primes defined by the decomposition recurrence -/
def canonicalCount (p q : ℕ) : List ℕ → List ℕ → ℤ
| [], [] => 1
| 0 :: g', h =>
  (canonicalCount p q g' h) ^ p
| [], 0 :: h' =>
  (canonicalCount p q [] h') ^ q
| (x + 1) :: g', 0 :: h' =>
  (canonicalCount p q ((x + 1) :: g') h') ^ q
| (x + 1) :: g', [] =>
  p * canonicalCount p q (x :: g') []
| [], (y + 1) :: h' =>
  q * canonicalCount p q [] (y :: h')
| (x + 1) :: g', (y + 1) :: h' =>
  p * canonicalCount p q (x :: g') ((y + 1) :: h') +
  q * canonicalCount p q ((x + 1) :: g') (y :: h') -
  (p * q : ℤ) * canonicalCount p q (x :: g') (y :: h')
termination_by g h => (g.map (· + 1)).sum + (h.map (· + 1)).sum
decreasing_by
  all_goals
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    omega
