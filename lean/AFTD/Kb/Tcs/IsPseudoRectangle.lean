import AFTD.Prelude

/-!
# IsPseudoRectangle

Topic: circuits   Node: fa793107b7a7

Provenance: formalization of a published result. Source: scout/2612-50671-a-superpolynomial-lower-bound-for-read-r-branching-programs.md:749

A set R of Boolean assignments on X is a pseudo-rectangle for subsets U and V of X if U and V are disjoint, and for every pair of inputs x and y in R agreeing outside U ∪ V, the crossed input defined by taking x on U and y on its complement also belongs to R.
-/

open Classical in
/-- A pseudo-rectangle with respect to a pair of disjoint variable sets (U, V). -/
def IsPseudoRectangle {X : Type*} (U V : Set X) (R : Set (X → Bool)) : Prop :=
  Disjoint U V ∧
  ∀ (x y : X → Bool), x ∈ R → y ∈ R →
    (∀ w, w ∉ U → w ∉ V → x w = y w) →
    (fun w => if w ∈ U then x w else y w) ∈ R
