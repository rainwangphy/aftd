import AFTD.Prelude

/-!
# is_xos

Topic: fair_division   Node: 91f75a83ebd9

Provenance: original. Related work: arXiv:2612.42896 Section 2.1, p. 2

A set function v on subsets of a finite set M is XOS (fractionally subadditive) if it is the pointwise maximum of a nonempty finite family of nonnegative additive valuations.
-/

/-- A set function is XOS if it is the pointwise maximum of a nonempty finite collection of nonnegative additive valuations. -/
def is_xos {M : Type} [Fintype M] (v : Finset M → ℝ) : Prop :=
  ∃ (W : Finset (M → ℝ)), W.Nonempty ∧
    (∀ w ∈ W, ∀ e, 0 ≤ w e) ∧
    ∀ S, (∀ w ∈ W, ∑ e ∈ S, w e ≤ v S) ∧ ∃ w ∈ W, v S = ∑ e ∈ S, w e
