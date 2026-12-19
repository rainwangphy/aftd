import AFTD.Prelude
import AFTD.Kb.Tcs.NandCircuitGate

/-!
# nand_gate_eval

Topic: np_completeness   Node: 8a4fe1f8ed97

Provenance: formalization of a published result. Source: scout/2612-29353-programmable-polynomial-graphs-np-completeness-of-andreev-s.md:535

Given an input assignment x : Fin n → Bool, a list of previous gate outputs prev : List Bool, and a gate g : NandCircuitGate n, nand_gate_eval evaluates g: an input gate returns x i, a const gate returns b, and a nand j1 j2 gate returns !(prev.getD j1 false && prev.getD j2 false).
-/

/-- Evaluation of a single straight-line gate given an input assignment and earlier gate values. -/
def nand_gate_eval {n : ℕ} (x : Fin n → Bool) (prev : List Bool) : NandCircuitGate n → Bool
| .input i => x i
| .const b => b
| .nand j1 j2 => !(prev.getD j1 false && prev.getD j2 false)
