import AFTD.Prelude

/-!
# ArithGate

Topic: algorithms   Node: 082c6d12d580

Provenance: original. Related work: arXiv:2611.02154, Section 2.2

A gate in a division-free arithmetic straight-line program over a commutative semiring R with variable set indexed by ι, consisting of variables, constants in R, or additions and multiplications of two previously computed gates indexed by natural numbers.
-/

/-- A gate in a division-free arithmetic straight-line program over a commutative semiring R. -/
inductive ArithGate (ι : Type*) (R : Type*) | var : ι → ArithGate ι R
  | const : R → ArithGate ι R
  | add : ℕ → ℕ → ArithGate ι R
  | mul : ℕ → ℕ → ArithGate ι R
