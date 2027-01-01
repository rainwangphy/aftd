import AFTD.Prelude

/-!
# school_choice_is_group_strategy_proof

Topic: matching_markets   Node: fd3023fce1ce

Provenance: formalization of a published result. Source: arXiv:2612.47842 Section 4 (line 599)

A mechanism φ : (I → Option S → Option S → Prop) → I → Option S is group strategy-proof if there do not exist preference profiles P and P' of strict total orders (IsStrictTotalOrder) on Option S and a coalition C : Finset I such that P' agrees with P outside C, every member i ∈ C weakly improves under P i (φ P' i = φ P i ∨ P i (φ P' i) (φ P i)), and at least one member i ∈ C strictly improves under P i (P i (φ P' i) (φ P i)).
-/

/-- A mechanism is group strategy-proof if no coalition of students can deviate to make all members weakly better off and at least one strictly better off. -/
def school_choice_is_group_strategy_proof
    {I S : Type*}
    (φ : (I → Option S → Option S → Prop) → I → Option S) : Prop := ¬ ∃ (P P' : I → Option S → Option S → Prop) (C : Finset I),
    (∀ j, IsStrictTotalOrder (Option S) (P j)) ∧
    (∀ j, IsStrictTotalOrder (Option S) (P' j)) ∧
    (∀ i, i ∉ C → P' i = P i) ∧
    (∀ i ∈ C, φ P' i = φ P i ∨ P i (φ P' i) (φ P i)) ∧
    (∃ i ∈ C, P i (φ P' i) (φ P i))
