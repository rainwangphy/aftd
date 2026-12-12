import AFTD.Prelude
import AFTD.Kb.Tcs.LuSeqX

/-!
# lu_seq_Z

Topic: graphs   Node: 703748da16ba

Provenance: formalization of a published result. Source: arXiv:2612.15984 Section 3.2, Eq. (18)

For a type R with addition, elements a, b in R, and natural number n, lu_seq_Z a b n is defined as lu_seq_X a b n ++ [a, b].
-/

/-- Sequence Z_n(a, b) = (X_n(a, b), a, b) -/
def lu_seq_Z {R : Type*} [Add R] (a b : R) (n : ℕ) : List R := lu_seq_X a b n ++ [a, b]
