import AFTD.Prelude
import AFTD.Kb.Tcs.Op75SubsetEncoding
import AFTD.Kb.Tcs.ReluEncodeNat

/-!
# op75_subset_encoding_length

Topic: np_completeness   Node: bb956b0d1ae8

Provenance: helper lemma. OP-75 subset-sum source encoding and reduction size.

The subset-sum source word length is one plus the sum over weights of one plus the length of the weight encoding, plus the target encoding length.
-/

theorem op75_subset_encoding_length (as : List ℕ) (t : ℕ) : (op75_subset_encoding as t).length = 1 + (as.map fun a => (relu_encode_nat a).length + 1).sum + (relu_encode_nat t).length := by
  induction as with
  | nil => simp [op75_subset_encoding, Nat.add_comm]
  | cons a as ih =>
    simp only [op75_subset_encoding, List.flatMap_cons, List.length_append, List.length_cons,
      List.map_cons, List.sum_cons] at ih ⊢
    omega
