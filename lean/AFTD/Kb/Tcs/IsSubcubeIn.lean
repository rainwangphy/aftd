import AFTD.Prelude

/-!
# is_subcube_in

Topic: learning   Node: 6482623f76e3

Provenance: formalization of a published result. Source: arXiv:2612.41877 Section 2 line 134

For a finite set C of Boolean functions X → Bool, a concept c : X → Bool, and a finite subset S : Finset X, the S-cube at c is contained in C if every c' : X → Bool that agrees with c on all coordinates outside S belongs to C.
-/

/-- The S-cube at c is contained in C if every concept agreeing with c outside S belongs to C. -/
def is_subcube_in {X : Type*} (C : Finset (X → Bool)) (c : X → Bool) (S : Finset X) : Prop := ∀ c' : X → Bool, (∀ x, x ∉ S → c' x = c x) → c' ∈ C
