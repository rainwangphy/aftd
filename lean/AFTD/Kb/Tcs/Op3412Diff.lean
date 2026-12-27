import AFTD.Prelude

/-!
# op3412_diff

Topic: combinatorics   Node: bf75ca6126fa

Provenance: helper lemma. Auxiliary result for OP-3412, arXiv:2612.14000, Question 9.2(b).

The kth unnormalized centered difference of the monomial z to the power m, evaluated at the integer z.
-/

def op3412_diff (m : ℕ) : ℕ → ℤ → ℤ | 0, z => z ^ m | k+1, z => op3412_diff m k (z+1) - op3412_diff m k (z-1)
