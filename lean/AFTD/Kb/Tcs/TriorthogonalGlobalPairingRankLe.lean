import AFTD.Prelude
import AFTD.Kb.Tcs.TriorthogonalGlobalPairingRank

/-!
# triorthogonal_global_pairing_rank_le

Topic: information   Node: a5fc030830f6

Provenance: helper lemma. arXiv:2612.41005, Sanity check for the pairing in Section II-B, equation (4).

For binary matrices B and L with h and k rows respectively and n columns, the global pairing rank is at most h.
-/

theorem triorthogonal_global_pairing_rank_le
    {h k n : ℕ} (B : Matrix (Fin h) (Fin n) (ZMod 2))
    (L : Matrix (Fin k) (Fin n) (ZMod 2)) :
    triorthogonal_global_pairing_rank B L ≤ h := by
  classical
  unfold triorthogonal_global_pairing_rank
  exact (Matrix.rank_le_card_height _).trans (by simp)
