import AFTD.Prelude

/-!
# school_choice_is_non_bossy

Topic: matching_markets   Node: 6bf5c40259fc

Provenance: formalization of a published result. Source: arXiv:2612.47842 Section 4 (line 599)

A mechanism φ : (I → Option S → Option S → Prop) → I → Option S is non-bossy if for any two profiles P and P' whose components are strict total orders (IsStrictTotalOrder) on Option S and any student i : I such that P' j = P j for all j ≠ i, if student i receives the same assignment under both profiles (φ P' i = φ P i), then the entire assignment is unchanged (φ P' = φ P).
-/

/-- A mechanism is non-bossy if no student can change another student's assignment without changing their own. -/
def school_choice_is_non_bossy
    {I S : Type*} [DecidableEq I] [DecidableEq S]
    (φ : (I → Option S → Option S → Prop) → I → Option S) : Prop := ∀ (P P' : I → Option S → Option S → Prop) (i : I),
    (∀ j, j ≠ i → P' j = P j) →
    (∀ j, IsStrictTotalOrder (Option S) (P j)) →
    (∀ j, IsStrictTotalOrder (Option S) (P' j)) →
    φ P' i = φ P i → φ P' = φ P
