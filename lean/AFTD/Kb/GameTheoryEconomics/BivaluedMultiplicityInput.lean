import AFTD.Prelude
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.RatSelfDelimitingCode

/-!
# bivalued_multiplicity_input

Topic: fair_division   Node: 2404f08c1856

Provenance: helper lemma. OP-4779, arXiv:2612.48002 §8. Binary encoding choice for the multiplicity question using the existing self-delimiting codes.

For n agents and k types encode n and k, then the k multiplicities in type order, then the n by k rational values in row-major order, all as self-delimiting binary fields.
-/

def bivalued_multiplicity_input {n k : ℕ} (m : Fin k → ℕ) (v : Fin n → Fin k → ℚ) : List Bool :=
  nat_self_delimiting_code n ++ nat_self_delimiting_code k ++
    (List.ofFn m).flatMap nat_self_delimiting_code ++
    (List.ofFn v).flatMap (fun row => (List.ofFn row).flatMap rat_self_delimiting_code)
