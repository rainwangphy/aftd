import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridAlg
import AFTD.Kb.Tcs.MrGridX

/-!
# mr_grid_high_span

Topic: information   Node: 6f24d2770009

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The submodule (ideal) $I^t$ of the modular group algebra, spanned over $\mathbb{Z}/32\mathbb{Z}$ by all monomials $\prod_r X_r^{\beta_r}$ of total degree at least $t$.
-/

/-- The degree-≥t monomial span (ideal I^t) inside ZMod 32 [F_2^d]. -/
noncomputable def mr_grid_high_span (d t : ℕ) : Submodule (ZMod 32) (mr_grid_alg d) := Submodule.span (ZMod 32) {x : mr_grid_alg d | ∃ β : Fin d → ℕ, t ≤ ∑ r, β r ∧ x = ∏ r, mr_grid_X d r ^ β r}
