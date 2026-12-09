import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorPartition
import AFTD.Kb.Tcs.TwoColorCSet

/-!
# two_color_c_prime

Topic: combinatorics   Node: 4e8e1b5180ee

Provenance: formalization of a published result. Source: arXiv:2612.10649, Section 1

C'(k, m, n) is the sum over all partitions π in C(k, m, n) of (-1)^(e_b(π) + e_g(π)), where e_b(π) and e_g(π) denote the number of blue and green even parts, respectively.
-/

/-- The signed sum C'(k, m, n) of two-color partitions weighted by (-1) raised to the total number of even parts. -/
def two_color_c_prime (k m n : ℕ) : ℤ := ∑ π ∈ two_color_c_set k m n,
    (-1 : ℤ) ^ ((π.blue.parts.filter Even).card + (π.green.parts.filter Even).card)
