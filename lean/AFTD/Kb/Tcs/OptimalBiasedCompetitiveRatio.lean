import AFTD.Prelude

/-!
# optimalBiasedCompetitiveRatio

Topic: online_algorithms   Node: 2838a38787d2

Provenance: formalization of a published result. Source: arXiv:2612.17040 Sec. 5

For p : ℝ, optimalBiasedCompetitiveRatio p is the infimum sInf of the set of all R : ℝ for which there exist two valid discrete search strategies S₁, S₂ : Bool × (ℕ → ℝ) (with positive turn points strictly increasing in steps of 2 and unbounded in both directions) and a constant c : ℝ such that for all t with 1 ≤ |t|, p * cost(S₁, t) + (1 - p) * cost(S₂, t) ≤ R * |t| + c, where cost(S, t) is 2 * (∑ j ∈ Finset.range i, S.2 j) + |t| for the unique round i finding t.
-/

/-- The optimal competitive ratio for linear search with a biased coin with parameter p. -/
noncomputable def optimalBiasedCompetitiveRatio (p : ℝ) : ℝ :=
  open Classical in
  let cost (S : Bool × (ℕ → ℝ)) (t : ℝ) : ℝ :=
    let targetRight : Bool := 0 < t
    let roundRight (i : ℕ) : Bool := if i % 2 = 0 then S.1 else !S.1
    let isFinding (i : ℕ) : Prop :=
      roundRight i = targetRight ∧ |t| ≤ S.2 i ∧
      ∀ j < i, roundRight j = targetRight → S.2 j < |t|
    if h : ∃ i, isFinding i then
      2 * (∑ j ∈ Finset.range (Classical.choose h), S.2 j) + |t|
    else 0
  let isValid (S : Bool × (ℕ → ℝ)) : Prop :=
    (∀ i, 0 < S.2 i) ∧ (∀ i, S.2 i < S.2 (i + 2)) ∧
    (∀ M : ℝ, ∃ i, M < S.2 (2 * i) ∧ M < S.2 (2 * i + 1))
  let isCompetitive (S₁ S₂ : Bool × (ℕ → ℝ)) (R : ℝ) : Prop :=
    isValid S₁ ∧ isValid S₂ ∧
    ∃ c : ℝ, ∀ t : ℝ, 1 ≤ |t| →
      p * cost S₁ t + (1 - p) * cost S₂ t ≤ R * |t| + c
  sInf { R : ℝ | ∃ S₁ S₂ : Bool × (ℕ → ℝ), isCompetitive S₁ S₂ R }
