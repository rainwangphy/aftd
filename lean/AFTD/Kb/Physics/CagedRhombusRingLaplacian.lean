import AFTD.Prelude
import AFTD.Kb.Physics.CagedRhombusRingGradient

/-!
# caged_rhombus_ring_laplacian

Topic: condensed_matter   Node: 8336c0bd9cf8

Provenance: helper lemma. helper definition for OP-3188 (random caged spin rhombi; proposed here from the uniform caging family of arXiv:2411.35842)

For N : ℕ and signs b : Fin N → Bool, the covariant graph Laplacian L_N(b) of the N-cell rhombus ring: the real square matrix indexed by Fin N × Fin 3 × Fin 3 equal to Dᵀ D for D = caged_rhombus_ring_gradient N b. It is the symmetric matrix of the quadratic form Σ_j (‖f(h_j) − f(a_j)‖² + ‖f(a_j) − P_{b_j} f(h_{j+1})‖² + ‖f(h_j) − f(c_j)‖² + ‖f(c_j) − Q_{b_j} f(h_{j+1})‖²).
-/

noncomputable def caged_rhombus_ring_laplacian (N : ℕ) (b : Fin N → Bool) :
    Matrix (Fin N × Fin 3 × Fin 3) (Fin N × Fin 3 × Fin 3) ℝ :=
  (caged_rhombus_ring_gradient N b).transpose * caged_rhombus_ring_gradient N b
