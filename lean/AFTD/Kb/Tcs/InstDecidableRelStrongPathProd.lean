import AFTD.Prelude
import AFTD.Kb.Tcs.StrongPathProd
import AFTD.Kb.Physics.InstDecidableRelPathGraph

/-!
# instDecidableRelStrongPathProd

Topic: combinatorics   Node: 1b88d0f94958

Provenance: helper lemma. step towards strong_path_prod_cooling_number_ne_isoperimetric_time

The adjacency relation of the strong path product P_m ⊠ P_n is decidable.
-/

/-- Decidability instance for the adjacency relation of the strong product of two path graphs. -/
instance instDecidableRelStrongPathProd (m n : ℕ) : DecidableRel (strongPathProd m n).Adj := fun x y => by
  dsimp [strongPathProd]
  infer_instance
