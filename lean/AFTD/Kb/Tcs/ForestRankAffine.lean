import AFTD.Prelude

/-!
# forest_rank_affine

Topic: combinatorics   Node: e56dec73bd50

Provenance: original. Related work: Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Isolate the exact first-order identity for a rank-one perturbation of a determinant.

A function f from real 4 by 4 matrices to a real module is forest_rank_affine if at each X a single real linear map L on the matrix space satisfies f(X+uvᵀ)=f(X)+L(uvᵀ) for every pair of real four-vectors u,v.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

def forest_rank_affine {E : Type} [AddCommGroup E] [Module ℝ E] (f : Matrix (Fin 4) (Fin 4) ℝ → E) : Prop :=
  ∀ X, ∃ L : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] E,
    ∀ u v : Fin 4 → ℝ, f (X + vecMulVec u v) = f X + L (vecMulVec u v)
