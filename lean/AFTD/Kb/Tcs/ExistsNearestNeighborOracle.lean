import AFTD.Prelude
import AFTD.Kb.Tcs.IsNearestNeighborOracle

/-!
# exists_nearest_neighbor_oracle

Topic: learning   Node: 0fb31a676b78

Provenance: helper lemma. arXiv:2612.13902 Section 1

For every nonempty finite subset H of {0,1}^d, there exists a nearest-neighbor oracle for H.
-/

/-- Every nonempty finite subset of the Boolean hypercube admits a nearest-neighbor oracle. -/
theorem exists_nearest_neighbor_oracle {d : ℕ} (H : Finset (Fin d → Bool)) (hH : H.Nonempty) :
    ∃ O : (Fin d → Bool) → Fin d → Bool, is_nearest_neighbor_oracle H O := by
  classical
  choose O hO using fun q : Fin d → Bool =>
    Finset.exists_min_image H (fun h => hammingDist q h) hH
  exact ⟨O, fun q => hO q⟩
