import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridAlg

/-!
# mr_grid_alg_fintype

Topic: information   Node: 3027574a7ebc

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

Finiteness of the modular group algebra $\mathbb{Z}/32\mathbb{Z}[\mathbb{F}_2^d]$, as a finite set of coefficient functions taking values in $\mathbb{Z}/32\mathbb{Z}$.
-/

/-- Fintype instance for the modular group algebra (transport along ofCoeff/coeff). -/
noncomputable instance mr_grid_alg_fintype (d : ℕ) : Fintype (mr_grid_alg d) := Fintype.ofEquiv (Multiplicative (Fin d → ZMod 2) →₀ ZMod 32) { toFun := fun c => MonoidAlgebra.ofCoeff c, invFun := fun x => x.coeff, left_inv := by intro c; rfl, right_inv := by intro x; cases x; rfl }
