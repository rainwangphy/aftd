import AFTD.Prelude

/-!
# constants_and_singletons

Topic: learning   Node: 6e3485f0036d

Provenance: formalization of a published result. Source: OP-3956

For a type X, constants_and_singletons X is the binary concept class consisting of the all-zeros function, the all-ones function, and the singleton indicator functions that evaluate to true on exactly one point i in X and false elsewhere.
-/

/-- The binary concept class on X consisting of constant functions and singleton indicators. -/
def constants_and_singletons (X : Type*) [DecidableEq X] : Set (X → Bool) := {fun _ => false, fun _ => true} ∪ {h | ∃ i : X, h = fun x => decide (x = i)}
