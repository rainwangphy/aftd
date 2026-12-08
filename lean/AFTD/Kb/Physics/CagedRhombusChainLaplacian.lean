import AFTD.Prelude
import AFTD.Kb.Physics.CagedRhombusP
import AFTD.Kb.Physics.CagedRhombusQ

/-!
# caged_rhombus_chain_laplacian

Topic: condensed_matter   Node: dc14577b623a

Provenance: helper lemma. helper definition for OP-3188 (random caged spin rhombi; proposed here from the uniform caging family of arXiv:2411.35842)

For signs b : ℤ → Bool, the covariant graph Laplacian of the infinite rhombus chain as a map on spin fields f : ℤ × Fin 3 → (Fin 3 → ℝ) (cell j, vertex kind 0 = hub h_j, 1 = a_j, 2 = c_j). With P_j = caged_rhombus_p (b j) and Q_j = caged_rhombus_q (b j): (L f)(a_j) = 2 f(a_j) − f(h_j) − P_j f(h_{j+1}); (L f)(c_j) = 2 f(c_j) − f(h_j) − Q_j f(h_{j+1}); (L f)(h_j) = 2 f(h_j) − f(a_j) − f(c_j) + P_{j−1}ᵀ (P_{j−1} f(h_j) − f(a_{j−1})) + Q_{j−1}ᵀ (Q_{j−1} f(h_j) − f(c_{j−1})). This is the operator of the quadratic form Σ_j (‖f(h_j) − f(a_j)‖² + ‖f(a_j) − P_j f(h_{j+1})‖² + ‖f(h_j) − f(c_j)‖² + ‖f(c_j) − Q_j f(h_{j+1})‖²).
-/

noncomputable def caged_rhombus_chain_laplacian (b : ℤ → Bool) (f : ℤ × Fin 3 → Fin 3 → ℝ) :
    ℤ × Fin 3 → Fin 3 → ℝ :=
  fun x =>
    if x.2 = 0 then
      (2 : ℝ) • f (x.1, 0) - f (x.1, 1) - f (x.1, 2)
        + Matrix.mulVec (caged_rhombus_p (b (x.1 - 1))).transpose
            (Matrix.mulVec (caged_rhombus_p (b (x.1 - 1))) (f (x.1, 0)) - f (x.1 - 1, 1))
        + Matrix.mulVec (caged_rhombus_q (b (x.1 - 1))).transpose
            (Matrix.mulVec (caged_rhombus_q (b (x.1 - 1))) (f (x.1, 0)) - f (x.1 - 1, 2))
    else if x.2 = 1 then
      (2 : ℝ) • f (x.1, 1) - f (x.1, 0) - Matrix.mulVec (caged_rhombus_p (b x.1)) (f (x.1 + 1, 0))
    else
      (2 : ℝ) • f (x.1, 2) - f (x.1, 0) - Matrix.mulVec (caged_rhombus_q (b x.1)) (f (x.1 + 1, 0))
