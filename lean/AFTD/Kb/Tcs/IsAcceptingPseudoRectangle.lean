import AFTD.Prelude
import AFTD.Kb.Tcs.IsPseudoRectangle

/-!
# IsAcceptingPseudoRectangle

Topic: circuits   Node: 6120f7a86fc4

Provenance: formalization of a published result. Source: scout/2612-50671-a-superpolynomial-lower-bound-for-read-r-branching-programs.md:752

A pseudo-rectangle R for subsets U and V is accepting for a Boolean function f if it is a pseudo-rectangle for U and V and every input in R satisfies f x = true.
-/

open Classical in
/-- An accepting pseudo-rectangle for a Boolean function f. -/
def IsAcceptingPseudoRectangle {X : Type*} (f : (X → Bool) → Bool) (U V : Set X)
    (R : Set (X → Bool)) : Prop :=
  IsPseudoRectangle U V R ∧ ∀ x ∈ R, f x = true
