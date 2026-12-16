import AFTD.Prelude
import AFTD.Kb.Tcs.DoubleCirculantCubicCode

/-!
# double_circulant_cubic_min_dist

Topic: information   Node: 10fe80f62757

Provenance: formalization of a published result. Source: arXiv:2612.19877, Section 3.3

The minimum Hamming distance of the binary double circulant cubic residue code CP is the infimum of the Hamming weights (hammingNorm) of all non-zero codewords in CP.
-/

/-- Minimum Hamming distance of the double circulant cubic residue code CP. -/
noncomputable def double_circulant_cubic_min_dist (p : ℕ) [NeZero p] : ℕ := sInf (hammingNorm '' { c | c ∈ double_circulant_cubic_code p ∧ c ≠ 0 })
