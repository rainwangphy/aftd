import AFTD.Prelude

/-!
# forest_block_matrix

Topic: combinatorics   Node: 92f7214bd0ce

Provenance: original. Related work: Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Encode a partition by any labelling with its classes as the nonempty fibres. The matrix is the Gram matrix of its incidence columns.

The real 4 by 4 matrix forest_block_matrix π has entry 1 at i,j precisely when π i = π j and entry 0 otherwise. The labelling π is any map from Fin 4 to Fin 4.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

noncomputable def forest_block_matrix (π : Fin 4 → Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if π i = π j then 1 else 0
