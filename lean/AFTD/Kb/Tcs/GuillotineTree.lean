import AFTD.Prelude

/-!
# GuillotineTree

Topic: algorithms   Node: f40921c63dc4

Provenance: formalization of a published result. Source: arXiv:2611.36704 Sec. 4.1, Complete Rectangulations are no Easier to Guard

An inductive type GuillotineTree (α : Type*) parameterized by a type α, with three constructors: leaf : GuillotineTree α, cutH : α → GuillotineTree α → GuillotineTree α → GuillotineTree α taking a cut coordinate of type α and two child subtrees, and cutV : α → GuillotineTree α → GuillotineTree α → GuillotineTree α taking a cut coordinate of type α and two child subtrees.
-/

/-- An inductive type GuillotineTree α parameterized by α with leaf, cutH, and cutV constructors. -/
inductive GuillotineTree (α : Type*) | leaf : GuillotineTree α
  | cutH : α → GuillotineTree α → GuillotineTree α → GuillotineTree α
  | cutV : α → GuillotineTree α → GuillotineTree α → GuillotineTree α
  deriving DecidableEq, Repr
