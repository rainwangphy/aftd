import AFTD.Prelude
import AFTD.Kb.Tcs.IsTriorthogonalMatrix
import AFTD.Kb.Tcs.TriorthogonalZDistance
import AFTD.Kb.Tcs.TriorthogonalCodeMinLength

/-!
# triorthogonal_code_min_length_le_of_witness

Topic: information   Node: 6c50e33d50f9

Provenance: helper lemma. arXiv:2612.41005, Section I

If there exist an h by n binary check matrix B with even-weight rows and a k by n binary logical matrix L with odd-weight rows such that the block matrix formed by stacking B and L is triorthogonal and has Z-distance at least d_Z, then the minimum triorthogonal block length n_2(k, d_Z) is at most n.
-/

/-- Any valid binary triorthogonal code of length n provides an upper bound on n_2(k, d_Z). -/
theorem triorthogonal_code_min_length_le_of_witness {h k n d_Z : ℕ}
    (B : Matrix (Fin h) (Fin n) (ZMod 2)) (L : Matrix (Fin k) (Fin n) (ZMod 2))
    (h_tri : is_triorthogonal_matrix (Matrix.fromRows B L))
    (h_B : ∀ i : Fin h, ∑ c : Fin n, B i c = 0)
    (h_L : ∀ j : Fin k, ∑ c : Fin n, L j c = 1)
    (h_dist : d_Z ≤ triorthogonal_z_distance B L) :
    triorthogonal_code_min_length k d_Z ≤ n := by
  apply Nat.sInf_le
  exact ⟨h, B, L, h_tri, h_B, h_L, h_dist⟩
