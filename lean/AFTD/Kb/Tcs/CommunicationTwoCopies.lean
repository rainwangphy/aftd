import AFTD.Prelude

/-!
# communication_two_copies

Topic: communication   Node: c46e3f5bd4ba

Provenance: formalization of a published result. Source: arXiv:2612.49535, Section Setup

Given a two-party function f : X → Y → α, its two-copy version f^(x 2) : (X × X) → (Y × Y) → (α × α) evaluates f on the first and second coordinate pairs independently.
-/

/-- The two-copy direct product communication problem f^(x 2) for Alice and Bob. -/
def communication_two_copies {X Y α : Type*} (f : X → Y → α) : (X × X) → (Y × Y) → (α × α) := fun x y => (f x.1 y.1, f x.2 y.2)
