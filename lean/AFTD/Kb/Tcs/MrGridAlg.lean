import AFTD.Prelude

/-!
# mr_grid_alg

Topic: information   Node: 6961e5193e7c

Provenance: helper lemma. step towards op_4443_five_row_mr_grid_char2_baseline_bound

The modular group algebra $R[G]$ with $R=\mathbb{Z}/32\mathbb{Z}$ and $G=\mathbb{F}_2^d$, where the finite field $\mathbb{F}_{2^d}$ is identified additively with $\mathbb{F}_2^d$.
-/

/-- Group algebra ZMod 32 [F_2^d] used for the augmentation-ideal argument. -/
abbrev mr_grid_alg (d : ℕ) : Type := MonoidAlgebra (ZMod 32) (Multiplicative (Fin d → ZMod 2))
