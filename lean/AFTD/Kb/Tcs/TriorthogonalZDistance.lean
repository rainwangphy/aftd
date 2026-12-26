import AFTD.Prelude

/-!
# triorthogonal_z_distance

Topic: information   Node: 01e41e73cce5

Provenance: formalization of a published result. Source: arXiv:2612.41005 Section II-A, Eq. (3); Nezami-Haah 2022

The Z-distance of a binary CSS code with X-check matrix B and logical X-matrix L is the minimum Hamming weight of a vector z such that Bz = 0 and Lz ≠ 0.
-/

/-- The Z-distance of a binary triorthogonal matrix with row partition (B, L) is the minimum Hamming weight of a vector z such that Bz = 0 and Lz ≠ 0. -/
noncomputable def triorthogonal_z_distance {h k n : ℕ}
    (B : Matrix (Fin h) (Fin n) (ZMod 2)) (L : Matrix (Fin k) (Fin n) (ZMod 2)) : ℕ :=
  sInf (hammingNorm '' { z : Fin n → ZMod 2 | Matrix.mulVec B z = 0 ∧ Matrix.mulVec L z ≠ 0 })
