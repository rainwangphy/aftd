import AFTD.Prelude
import AFTD.Kb.Tcs.NandGateEval
import AFTD.Kb.Tcs.NandCircuitGate

/-!
# nand_circuit_eval

Topic: np_completeness   Node: 59bc95a38483

Provenance: formalization of a published result. Source: scout/2612-29353-programmable-polynomial-graphs-np-completeness-of-andreev-s.md:535

Given a circuit represented as a list of gates gates : List (NandCircuitGate n) and an input assignment x : Fin n → Bool, nand_circuit_eval evaluates the circuit by folding nand_gate_eval from left to right starting with an empty list of previous outputs, returning the Boolean value of the last gate (or false if gates is empty).
-/

/-- Evaluation of a straight-line NAND circuit on an input assignment x. -/
def nand_circuit_eval {n : ℕ} (gates : List (NandCircuitGate n)) (x : Fin n → Bool) : Bool := let vals := List.foldl (fun acc g => acc ++ [nand_gate_eval x acc g]) [] gates
  vals.getLastD false
