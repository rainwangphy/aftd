import AFTD.Prelude

/-!
# is_rainbow_zero_sum_free

Topic: combinatorics   Node: 2c165cad8dec

Provenance: formalization of a published result. Source: arXiv:2612.30376 Definition 4.2

A colouring of the non-zero elements of ZMod m is rainbow-zero-sum-free if there is no non-empty subset of (ZMod m) \ {0} whose elements sum to zero and receive pairwise distinct colours.
-/

/-- A colouring of the non-zero elements of ZMod m is rainbow-zero-sum-free if no non-empty subset summing to zero has all its elements receiving pairwise distinct colours. -/
def is_rainbow_zero_sum_free {m : ℕ} {X : Type*}
    (φ : {x : ZMod m // x ≠ 0} → X) : Prop := ¬ ∃ (S : Finset {x : ZMod m // x ≠ 0}), S.Nonempty ∧ (∑ x ∈ S, x.val) = 0 ∧
    ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → φ x = φ y → x = y
