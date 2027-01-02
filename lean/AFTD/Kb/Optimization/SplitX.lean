import AFTD.Prelude

/-!
# split_x

Topic: integer_programming   Node: 30d06be1fffd

Provenance: formalization of a published result. Source: arXiv:2612.42422 Section 2

Given a type V with decidable equality, a function old_copies : Sym2 (V × Fin 2) → ℕ, and an unordered pair e : Sym2 (V × Fin 2), split_x old_copies e is the real number equal to: 0 if e is diagonal (e.IsDiag); 1 if e is not diagonal but (Sym2.map Prod.fst e).IsDiag; and (old_copies e : ℝ) / 2 otherwise.
-/

/-- The split edge vector x̂ on the corners V × Fin 2. -/
noncomputable def split_x {V : Type*} [DecidableEq V]
    (old_copies : Sym2 (V × Fin 2) → ℕ) (e : Sym2 (V × Fin 2)) : ℝ := if e.IsDiag then 0
  else if (Sym2.map Prod.fst e).IsDiag then 1
  else (old_copies e : ℝ) / 2
