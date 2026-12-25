import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridAlg

/-!
# mr_grid_X

Topic: information   Node: 9ae001e69dd1

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The augmentation generators $X_r := [e_r] - 1 \in \mathbb{Z}/32\mathbb{Z}[\mathbb{F}_2^d]$, where $e_r$ is the $r$-th standard basis vector of $\mathbb{F}_2^d$.
-/

/-- Augmentation-ideal generator X_r = [e_r] - 1 in the modular group algebra. -/
noncomputable def mr_grid_X (d : ℕ) (r : Fin d) : mr_grid_alg d := MonoidAlgebra.single (Multiplicative.ofAdd (Pi.single r (1 : ZMod 2))) (1 : ZMod 32) - 1
