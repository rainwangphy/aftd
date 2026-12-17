import AFTD.Prelude

/-!
# live_extension

Topic: learning   Node: bcdb58503813

Provenance: helper lemma. step towards stable_compression_le_two_mul_trace_no_clash_teaching

For a finite set W ⊆ X, a default δ : X → Bool and a class K of binary functions on X, the live extension of K is the class of functions g : X → Bool that agree with δ off W and agree with some h ∈ K on W.
-/

/-- Words that agree with δ off W and with a member of K on W. -/
def live_extension {X : Type*} (W : Finset X) (δ : X → Bool) (K : Set (X → Bool)) : Set (X → Bool) := {g | (∀ y ∉ W, g y = δ y) ∧ ∃ h ∈ K, ∀ y ∈ W, g y = h y}
