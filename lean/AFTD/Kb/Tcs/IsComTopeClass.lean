import AFTD.Prelude

/-!
# is_com_tope_class

Topic: learning   Node: fda1e41228b1

Provenance: formalization of a published result. Source: Bandelt, Chepoi and Knauer, arXiv:1507.06111, Definition 1 (FS and SE), with the full-sign tope convention for loopless systems.

Take an implicit type parameter {X : Type*} and an explicit finite class C : Finset (X → Bool). The predicate is_com_tope_class C means that C.Nonempty and there exists a set L : Set (X → Option Bool) satisfying all three conditions below. At each coordinate i the composition comp s t has value s i if it is some Boolean, and t i if s i is none. Say s and t are separated at i when there exists b : Bool with s i = some b and t i = some (!b). First, for every v : X → Bool, v belongs to C if and only if the vector i ↦ some (v i) belongs to L. Second, for all s and t in L, comp s (fun i => (t i).map Bool.not) belongs to L. Third, for all s and t in L and each i where they are separated, there exists a vector u in L with u i = none and u j = comp s t j for every j where s and t are not separated.
-/

/-- Nonempty full-sign tope set of a complex of oriented matroids, via face symmetry and strong elimination. -/
def is_com_tope_class {X : Type*} (C : Finset (X → Bool)) : Prop :=
  let comp := fun (s t : X → Option Bool) (i : X) =>
    match s i with
    | some b => some b
    | none => t i
  let sep := fun (s t : X → Option Bool) (i : X) =>
    ∃ b : Bool, s i = some b ∧ t i = some (!b)
  C.Nonempty ∧ ∃ L : Set (X → Option Bool),
    (∀ v : X → Bool, v ∈ C ↔ (fun i => some (v i)) ∈ L) ∧
    (∀ s ∈ L, ∀ t ∈ L, comp s (fun i => (t i).map Bool.not) ∈ L) ∧
    (∀ s ∈ L, ∀ t ∈ L, ∀ i, sep s t i →
      ∃ u ∈ L, u i = none ∧ ∀ j, ¬ sep s t j → u j = comp s t j)
