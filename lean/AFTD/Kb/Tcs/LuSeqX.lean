import AFTD.Prelude

/-!
# lu_seq_X

Topic: graphs   Node: e1699a21a7cf

Provenance: formalization of a published result. Source: arXiv:2612.15984 Section 3.2, Eq. (16)-(17)

For a type R with addition, elements a, b in R, and natural number n, lu_seq_X a b n is the sequence defined recursively by: X_0 = X_1 = [], and for n >= 2, X_n = X_{n/2} ++ [a + b] ++ X_{n/2} if n is even, and X_n = X_{n/2} ++ [a, b] ++ X_{n/2} if n is odd.
-/

/-- Recursive sequence X_n(a, b) over a type with addition -/
def lu_seq_X {R : Type*} [Add R] (a b : R) : ℕ → List R
  | 0 => []
  | 1 => []
  | n + 2 =>
    let s := a + b
    if (n + 2) % 2 = 0 then
      have : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
      lu_seq_X a b ((n + 2) / 2) ++ [s] ++ lu_seq_X a b ((n + 2) / 2)
    else
      have : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
      lu_seq_X a b ((n + 2) / 2) ++ [a, b] ++ lu_seq_X a b ((n + 2) / 2)
termination_by n => n
