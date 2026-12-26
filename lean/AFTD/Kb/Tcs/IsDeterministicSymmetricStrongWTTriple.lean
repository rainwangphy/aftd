import AFTD.Prelude

/-!
# IsDeterministicSymmetricStrongWTTriple

Topic: combinatorics   Node: db87e8b76790

Provenance: formalization of a published result. Source: arXiv:2612.41028 Sec. 4

A triple of positive real numbers (υ, α, β) is a deterministic atomwise-symmetric strong window-and-table (WT) triple if there exist a length σ ≥ 2 * υ and bounded measurable functions w, t : ℝ → ℝ such that supp(w) ⊆ [0, υ], ∫_ℝ w(x) dx = 1, w(x) ≥ 0 for all x, w(υ - x) = w(x) almost everywhere, supp(t) ⊆ [-υ, σ], t(x) ≥ 0 for all x, t(x) = 1 for all x ∈ (0, σ - υ), t(σ - υ - x) = t(x) almost everywhere, (w ⋆ t)(z) ≥ 1 for all z ∈ (0, σ), ∫_ℝ (w(x))^2 dx ≤ β, ∫_ℝ (t(x))^2 dx ≤ σ + α, and (w ⋆ w̃)(u) ≥ 0 for all u ∈ ℝ, where w̃(x) = w(-x).
-/

/-- Predicate for deterministic, atomwise-symmetric, strong window-and-table (WT) triples (υ, α, β). -/
def IsDeterministicSymmetricStrongWTTriple (υ α β : ℝ) : Prop := 0 < υ ∧ 0 < α ∧ 0 < β ∧
  ∃ (σ : ℝ) (w t : ℝ → ℝ),
    2 * υ ≤ σ ∧
    Measurable w ∧ (∃ C, ∀ x, |w x| ≤ C) ∧
    Measurable t ∧ (∃ C, ∀ x, |t x| ≤ C) ∧
    Function.support w ⊆ Set.Icc 0 υ ∧
    (∫ x, w x = 1) ∧
    (∀ x, 0 ≤ w x) ∧
    (∀ᵐ x, w (υ - x) = w x) ∧
    Function.support t ⊆ Set.Icc (-υ) σ ∧
    (∀ x, 0 ≤ t x) ∧
    (∀ x ∈ Set.Ioo 0 (σ - υ), t x = 1) ∧
    (∀ᵐ x, t (σ - υ - x) = t x) ∧
    (∀ z ∈ Set.Ioo 0 σ, 1 ≤ ∫ x, w x * t (z - x)) ∧
    (∫ x, (w x)^2 ≤ β) ∧
    (∫ x, (t x)^2 ≤ σ + α) ∧
    (∀ u, 0 ≤ ∫ x, w x * w (x - u))
