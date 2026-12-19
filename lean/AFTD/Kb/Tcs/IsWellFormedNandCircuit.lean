import AFTD.Prelude
import AFTD.Kb.Tcs.NandCircuitGate

/-!
# is_well_formed_nand_circuit

Topic: np_completeness   Node: f9f68736cceb

Provenance: formalization of a published result. Source: scout/2612-29353-programmable-polynomial-graphs-np-completeness-of-andreev-s.md:554

For a list gates : List (NandCircuitGate n), is_well_formed_nand_circuit asserts that for every position k : ℕ and all indices j1, j2 : ℕ, if the k-th gate in gates is NandCircuitGate.nand j1 j2, then j1 < k and j2 < k.
-/

/-- A straight-line NAND circuit is well-formed if every NAND gate references only strictly earlier gates. -/
def is_well_formed_nand_circuit {n : ℕ} (gates : List (NandCircuitGate n)) : Prop := ∀ (k : ℕ) (j1 j2 : ℕ), gates[k]? = some (NandCircuitGate.nand j1 j2) → j1 < k ∧ j2 < k
