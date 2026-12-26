import AFTD.Prelude
import AFTD.Kb.Tcs.TriorthogonalPivotChain

/-!
# triorthogonal_pivot_chain_length_le

Topic: information   Node: 7de8c630f3bd

Provenance: helper lemma. arXiv:2612.41005, Sanity check for Section IV, Step 1.

Any such chain has at most as many pivots as B has rows.
-/

theorem triorthogonal_pivot_chain_length_le
    {h k n : ℕ} (B : Matrix (Fin h) (Fin n) (ZMod 2))
    (L : Matrix (Fin k) (Fin n) (ZMod 2))
    {t : ℕ} (s : Fin t → Fin n) (T : Fin t → Fin n → ZMod 2)
    (hp : triorthogonal_pivot_chain B L s T) :
    t ≤ h := by
  classical
  have hi : LinearIndependent (ZMod 2) (fun j => fun r => B r (s j)) := hp.1
  simpa using hi.fintype_card_le_finrank
