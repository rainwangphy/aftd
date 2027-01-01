import AFTD.Prelude
import AFTD.Kb.Tcs.NatSelfDelimitingCode

/-!
# goods_count_matrix_code

Topic: fair_division   Node: 3b5d2e182bff

Provenance: helper lemma. OP-4779, arXiv:2612.48002 §8. Output encoding choice for the count matrix with dimensions known from the instance.

Encode a natural count matrix by concatenating the self-delimiting binary codes for its entries in row-major order.
-/

def goods_count_matrix_code {n k : ℕ} (x : Fin n → Fin k → ℕ) : List Bool :=
  (List.ofFn x).flatMap (fun row => (List.ofFn row).flatMap nat_self_delimiting_code)
