import AFTD.Prelude

/-!
# school_choice_is_strategy_proof

Topic: matching_markets   Node: 9e345f57c492

Provenance: formalization of a published result. Source: arXiv:2612.47842 Section 2 (Preliminaries)

A mechanism φ : (I → Option S → Option S → Prop) → I → Option S is strategy-proof if for any two profiles P and P' whose components are strict total orders (IsStrictTotalOrder) on Option S and any student i : I such that P' j = P j for all j ≠ i, either φ P i = φ P' i or student i strictly prefers φ P i to φ P' i under P i (that is, P i (φ P i) (φ P' i)).
-/

/-- A mechanism is strategy-proof if no student can strictly improve their assignment by misreporting. -/
def school_choice_is_strategy_proof
    {I S : Type*} [DecidableEq I] [DecidableEq S]
    (φ : (I → Option S → Option S → Prop) → I → Option S) : Prop := ∀ (P P' : I → Option S → Option S → Prop) (i : I),
    (∀ j, j ≠ i → P' j = P j) →
    (∀ j, IsStrictTotalOrder (Option S) (P j)) →
    (∀ j, IsStrictTotalOrder (Option S) (P' j)) →
    φ P i = φ P' i ∨ P i (φ P i) (φ P' i)
