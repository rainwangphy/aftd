import AFTD.Prelude

/-!
# NondetBranchingProgram

Topic: circuits   Node: a2fdd19e2f4d

Provenance: formalization of a published result. Source: scout/2612-50671-a-superpolynomial-lower-bound-for-read-r-branching-programs.md:201

A nondeterministic branching program over variable type X with state type State consists of a start state, an accepting sink state, a variable query function var assigning an input variable to each state, and a nondeterministic transition step function from State and Bool to Set State.
-/

/-- A nondeterministic branching program with query states and Boolean-labeled transitions. -/
structure NondetBranchingProgram (X : Type*) (State : Type*) where
  start : State
  accept : State
  var : State → X
  step : State → Bool → Set State
