import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorPartition

/-!
# two_color_c_set

Topic: combinatorics   Node: 11c2b574adc1

Provenance: formalization of a published result. Source: arXiv:2612.10649, Section 1

For positive integers k, m, n, C(k, m, n) is the set of two-color partitions π = (β, γ) of total size n such that the smallest part s across both partitions is odd and occurs at least m times in β, every blue even part is at least s + 2k - 1, and even parts are distinct in each color.
-/

/-- The finset C(k, m, n) of two-color partitions of n satisfying the degree k and multiplicity m conditions. -/
def two_color_c_set (k m n : ℕ) : Finset (TwoColorPartition n) := Finset.univ.filter fun π =>
    ∃ s ∈ π.blue.parts.toFinset,
      Odd s ∧
      m ≤ π.blue.parts.count s ∧
      (∀ x ∈ π.blue.parts + π.green.parts, s ≤ x) ∧
      (∀ x ∈ π.blue.parts, Even x → s + 2 * k - 1 ≤ x) ∧
      (π.blue.parts.filter Even).Nodup ∧
      (π.green.parts.filter Even).Nodup
