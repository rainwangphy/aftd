import AFTD.Prelude

/-!
# TwoCostSeller

Topic: mechanism_design   Node: 7d31e79ccc31

Provenance: formalization of a published result. Source: arXiv:2612.03036, Section 2 and Section 5

A two-cost seller with costs c₁ < c₂ (with c₁ ≥ 0) and probability a ∈ (0, 1) on c₁.
-/

/-- A two-cost seller with costs c₁ < c₂ (with c₁ ≥ 0) and probability a ∈ (0, 1) on c₁. -/
structure TwoCostSeller where
  c₁ : ℝ
  c₂ : ℝ
  a : ℝ
  hc : c₁ < c₂
  hc₁ : 0 ≤ c₁
  ha0 : 0 < a
  ha1 : a < 1
