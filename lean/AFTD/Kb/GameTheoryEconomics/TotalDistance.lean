import AFTD.Prelude

/-!
# total_distance

Topic: social_choice   Node: 8006c47d167b

Provenance: formalization of a published result. Source: Cai, Gao, Ramakrishnan, Wang, Distortion of Metric Voting with Bounded Randomness, arXiv:2602.08871, Section 2.2

The total distance from a candidate c to all voters in a pseudometric space under voter embedding fV and candidate embedding fC is the sum over all voters v of dist (fV v) (fC c).
-/

/-- The total distance (social cost) from candidate c to all voters. -/
noncomputable def total_distance {V C M : Type*} [Fintype V] [PseudoMetricSpace M]
    (fV : V → M) (fC : C → M) (c : C) : ℝ := ∑ v : V, dist (fV v) (fC c)
