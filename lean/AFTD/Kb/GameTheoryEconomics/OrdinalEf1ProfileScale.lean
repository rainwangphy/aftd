import AFTD.Prelude

/-!
# ordinal_ef1_profile_scale

Topic: fair_division   Node: beebccd4a31d

Provenance: original. Related work: arXiv:2612.18859 §2; OP-4471

Given natural numbers m, L, K, and h, the scale function ordinal_ef1_profile_scale m L K h is the real number min (m : ℝ) ((K : ℝ) + (m : ℝ) / (L : ℝ) + (h : ℝ) * (L : ℝ)).
-/

/-- The scale function B_L(K,h) = min(m, K + m/L + h*L) governing two-ranking recourse tradeoffs. -/
noncomputable def ordinal_ef1_profile_scale (m L K h : ℕ) : ℝ := min (m : ℝ) ((K : ℝ) + (m : ℝ) / (L : ℝ) + (h : ℝ) * (L : ℝ))
