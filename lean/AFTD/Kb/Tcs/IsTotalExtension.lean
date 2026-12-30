import AFTD.Prelude

/-!
# is_total_extension

Topic: learning   Node: 70abec6c45b7

Provenance: formalization of a published result. Source: arXiv:2407.07765

A total concept class F is a total extension of a partial concept class H if every partial concept in H has an extension in F that agrees wherever the partial concept is defined.
-/

/-- A total class F is a total extension of a partial class H if every h in H has an extension f in F agreeing with h wherever h is defined. -/
def is_total_extension {X : Type*} (F : Set (X → Bool)) (H : Set (X → Option Bool)) : Prop := ∀ h ∈ H, ∃ f ∈ F, ∀ x : X, ∀ b : Bool, h x = some b → f x = b
