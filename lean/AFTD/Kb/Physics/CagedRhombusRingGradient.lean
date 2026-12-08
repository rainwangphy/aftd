import AFTD.Prelude
import AFTD.Kb.Physics.CagedRhombusP
import AFTD.Kb.Physics.CagedRhombusQ

/-!
# caged_rhombus_ring_gradient

Topic: condensed_matter   Node: 94746543506a

Provenance: helper lemma. helper definition for OP-3188 (random caged spin rhombi; proposed here from the uniform caging family of arXiv:2411.35842)

For N : ℕ and signs b : Fin N → Bool, the edge-difference matrix of the N-cell rhombus ring, a real matrix with rows indexed by Fin N × Fin 4 × Fin 3 (cell j, edge type, spin component) and columns by Fin N × Fin 3 × Fin 3 (cell, vertex kind 0 = hub h, 1 = a, 2 = c, spin component). Applied to a spin field f it gives, in cell j: edge type 0: f(h_j) − f(a_j); type 1: f(a_j) − P f(h_{j+1}) with P = caged_rhombus_p (b j); type 2: f(h_j) − f(c_j); type 3: f(c_j) − Q f(h_{j+1}) with Q = caged_rhombus_q (b j); the next cell j+1 is finRotate N j (cyclic).
-/

noncomputable def caged_rhombus_ring_gradient (N : ℕ) (b : Fin N → Bool) :
    Matrix (Fin N × Fin 4 × Fin 3) (Fin N × Fin 3 × Fin 3) ℝ :=
  Matrix.of fun e v =>
    if e.2.1 = 0 then
      (if v.1 = e.1 ∧ v.2.2 = e.2.2 then (if v.2.1 = 0 then 1 else if v.2.1 = 1 then -1 else 0) else 0)
    else if e.2.1 = 1 then
      (if v.1 = e.1 ∧ v.2.1 = 1 ∧ v.2.2 = e.2.2 then 1 else 0) -
        (if v.1 = finRotate N e.1 ∧ v.2.1 = 0 then caged_rhombus_p (b e.1) e.2.2 v.2.2 else 0)
    else if e.2.1 = 2 then
      (if v.1 = e.1 ∧ v.2.2 = e.2.2 then (if v.2.1 = 0 then 1 else if v.2.1 = 2 then -1 else 0) else 0)
    else
      (if v.1 = e.1 ∧ v.2.1 = 2 ∧ v.2.2 = e.2.2 then 1 else 0) -
        (if v.1 = finRotate N e.1 ∧ v.2.1 = 0 then caged_rhombus_q (b e.1) e.2.2 v.2.2 else 0)
