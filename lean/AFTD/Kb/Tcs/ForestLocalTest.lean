import AFTD.Prelude
import AFTD.Kb.Tcs.ForestRankAffine

/-!
# forest_local_test

Topic: combinatorics   Node: 27facf6d9ff8

Provenance: original. Related work: Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. The inequality tests stability just on a diagonal line through a double zero.

The predicate forest_local_test F G H for three real functions of real 4 by 4 matrices requires forest_rank_affine for each function, F(0)=G(0)=0 and H(0)=2, and for every real symmetric X the inequality F(tX)H(tX)≤G(tX)² throughout some neighbourhood of the real parameter t=0.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

def forest_local_test (F G H : Matrix (Fin 4) (Fin 4) ℝ → ℝ) : Prop :=
  forest_rank_affine F ∧ forest_rank_affine G ∧ forest_rank_affine H ∧ F 0 = 0 ∧ G 0 = 0 ∧ H 0 = 2 ∧
  ∀ X : Matrix (Fin 4) (Fin 4) ℝ, X.IsSymm → ∀ᶠ t : ℝ in 𝓝 0, F (t • X) * H (t • X) ≤ G (t • X)^2
