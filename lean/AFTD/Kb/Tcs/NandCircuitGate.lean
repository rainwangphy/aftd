import AFTD.Prelude

/-!
# NandCircuitGate

Topic: np_completeness   Node: 5b70f5225e23

Provenance: formalization of a published result. Source: scout/2612-29353-programmable-polynomial-graphs-np-completeness-of-andreev-s.md:535

An inductive type NandCircuitGate n parameterized by the number of circuit inputs n : ℕ, with constructors input (taking an input variable index i : Fin n), const (taking a Boolean constant b : Bool), and nand (taking two unconstrained natural numbers j1, j2 : ℕ representing references to gate positions).
-/

/-- A gate in a straight-line NAND circuit on n inputs: an input variable, a constant, or a NAND of two earlier gate outputs. -/
inductive NandCircuitGate (n : ℕ) | input (i : Fin n)
| const (b : Bool)
| nand (j1 j2 : ℕ)
deriving DecidableEq, Repr
