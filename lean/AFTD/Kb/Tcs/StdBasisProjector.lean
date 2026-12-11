import AFTD.Prelude

/-!
# std_basis_projector

Topic: quantum   Node: b016987a4276

Provenance: formalization of a published result. Source: arXiv:2612.14414, Proposition 3

The standard rank-one projector F_a = e_a e_a^† onto the a-th basis state of ℂ^n is the diagonal matrix with 1 at (a, a) and 0 elsewhere.
-/

/-- The standard rank-one projection onto the a-th basis state in M_n(ℂ). -/
def std_basis_projector {n : ℕ} (a : Fin n) : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => if i = a then 1 else 0)
