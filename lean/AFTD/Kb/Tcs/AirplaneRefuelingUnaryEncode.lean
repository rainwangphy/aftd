import AFTD.Prelude
import AFTD.Kb.Tcs.ReluEncodeRat

/-!
# airplane_refueling_unary_encode

Topic: np_completeness   Node: 3346dba6a9e7

Provenance: formalization of a published result. Source: arXiv:2612.10978 Sec. 5

Unary encoding of an airplane refueling instance with n : ℕ jobs, positive integer processing times c : Fin n → ℕ+, positive integer weights v : Fin n → ℕ+, and rational threshold θ : ℚ into a Bool word: n copies of true followed by false; then for each job j : Fin n in order, (c j : ℕ) copies of true followed by false; then for each job j : Fin n in order, (v j : ℕ) copies of true followed by false; followed by relu_encode_rat θ.
-/

/-- Unary encoding of an airplane refueling instance into a Bool word. -/
def airplane_refueling_unary_encode (n : ℕ) (c : Fin n → ℕ+) (v : Fin n → ℕ+) (θ : ℚ) : List Bool := List.replicate n true ++ [false] ++
  (List.ofFn (fun j : Fin n => List.replicate (c j : ℕ) true ++ [false])).flatten ++
  (List.ofFn (fun j : Fin n => List.replicate (v j : ℕ) true ++ [false])).flatten ++
  relu_encode_rat θ
