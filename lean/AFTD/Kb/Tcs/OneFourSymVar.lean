import AFTD.Prelude

/-!
# one_four_sym_var

Topic: approximation   Node: a8fbb9b1c177

Provenance: helper lemma. step towards max_one_four_sat_basic_sdp_ratio_lt_seven_eighths

The variable of the symmetric MAX {1,4}-SAT blow-up formula with three variable families of size N each: family 0 is X (indices 0..N-1), family 1 is Y (indices N..2N-1), family 2 is W (indices 2N..3N-1). Formally `one_four_sym_var N f i` is the variable `f * N + i` of `Fin (3 * N)`.
-/

/-- The (f, i)-th variable of the symmetric three-family blow-up on 3*N variables. -/
def one_four_sym_var (N : ℕ) (f : Fin 3) (i : Fin N) : Fin (3 * N) := ⟨f.1 * N + i.1, by
    have hf : f.1 ≤ 2 := by have := f.2; omega
    have hmul : f.1 * N ≤ 2 * N := Nat.mul_le_mul_right N hf
    have hi := i.2; omega⟩
