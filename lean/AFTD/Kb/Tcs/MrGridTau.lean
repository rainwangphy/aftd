import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridAlg

/-!
# mr_grid_tau

Topic: information   Node: 7bb915f1f13a

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The augmentation map $\tau : R[G] \to R$ extracting the coefficient of the group identity $[0]$.
-/

/-- Coefficient of the identity element, as a ZMod 32-valued map. -/
noncomputable def mr_grid_tau (d : ℕ) (x : mr_grid_alg d) : ZMod 32 := (MonoidAlgebra.coeff x) (Multiplicative.ofAdd (0 : Fin d → ZMod 2))
