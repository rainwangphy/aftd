import AFTD.Prelude

/-!
# rand_heavy_test_prob

Topic: online_algorithms   Node: ed926f5cdbdd

Provenance: formalization of a published result. Source: arXiv:2612.41539, A tighter analysis of randomized cycle exploration, Definition 1

In state (a, b, d) with parameter α, the direct transition probability of the RandHeavyTest algorithm is 1 if b ≤ d + (1 + α)a, and (α * a) / (b - d - a) otherwise.
-/

/-- The direct transition probability of RandHeavyTest_α in state (a, b, d). -/
noncomputable def rand_heavy_test_prob (α a b d : ℝ) : ℝ := if b ≤ d + (1 + α) * a then 1 else (α * a) / (b - d - a)
