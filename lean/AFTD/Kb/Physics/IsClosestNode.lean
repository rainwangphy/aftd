import AFTD.Prelude

/-!
# is_closest_node

Topic: classical_mechanics   Node: d337183ba202

Provenance: formalization of a published result. Source: OP-3852

is_closest_node p N i r asserts that for natural numbers p, N, i, an index r : Fin (p + 1) satisfies: for all r' : Fin (p + 1), |(i : ℝ) - (r.val : ℝ) * (N : ℝ) / (p : ℝ)| ≤ |(i : ℝ) - (r'.val : ℝ) * (N : ℝ) / (p : ℝ)|, and if the distances are equal then r ≤ r' (ties broken toward smaller r).
-/

/-- Index r in Fin (p + 1) minimizing |i - rN/p|, breaking ties toward smaller r. -/
def is_closest_node (p N i : ℕ) (r : Fin (p + 1)) : Prop :=
  ∀ r' : Fin (p + 1),
    |(i : ℝ) - (r.val : ℝ) * (N : ℝ) / (p : ℝ)| ≤ |(i : ℝ) - (r'.val : ℝ) * (N : ℝ) / (p : ℝ)| ∧
    (|(i : ℝ) - (r.val : ℝ) * (N : ℝ) / (p : ℝ)| = |(i : ℝ) - (r'.val : ℝ) * (N : ℝ) / (p : ℝ)| → r ≤ r')
