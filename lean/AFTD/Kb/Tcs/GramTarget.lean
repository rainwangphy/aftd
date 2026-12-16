import AFTD.Prelude
import AFTD.Kb.Tcs.StandardSkewBasis

/-!
# gram_target

Topic: algebraic_complexity   Node: b52f69b1517f

Provenance: formalization of a published result. Source: arXiv:2612.24224, Section 4.1

The target matrix K_{ij} ⊗ I_b in the span problem for real Gram schemes of block size b.
-/

/-- Target matrix K_{ij} ⊗ I_b in the span problem for real Gram schemes. -/
def gram_target {b : ℕ} (i j : Fin b) : Matrix (Fin b × Fin b) (Fin b × Fin b) ℝ := open Matrix in
  kronecker (standard_skew_basis i j) (1 : Matrix (Fin b) (Fin b) ℝ)
