import AFTD.Prelude

/-!
# tsallis_s1

Topic: information   Node: bd48f3ad9599

Provenance: formalization of a published result. Source: arXiv:2612.11578, Section 3.2, line 1945

The binary order-1/2 Tsallis entropy profile function s_1(p) = Real.sqrt p + Real.sqrt (1 - p) - 1 for a real parameter p.
-/

/-- The binary order-1/2 Tsallis entropy profile function s_1(p) = sqrt(p) + sqrt(1 - p) - 1. -/
noncomputable def tsallis_s1 (p : ℝ) : ℝ := Real.sqrt p + Real.sqrt (1 - p) - 1
