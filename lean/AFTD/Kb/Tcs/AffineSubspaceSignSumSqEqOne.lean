import AFTD.Prelude
import AFTD.Kb.Tcs.Zmod2ToZmod3Sign

/-!
# affine_subspace_sign_sum_sq_eq_one

Topic: circuits   Node: 7a217d7b4157

Provenance: helper lemma. arXiv:2612.45030 Lemma 2 proof

For any vector $x \in (\mathbb{Z}/2\mathbb{Z})^N$, if its modulo 3 sign sum $\sum_{j=1}^N \sigma(x_j)$ is nonzero in $\mathbb{Z}/3\mathbb{Z}$, then its square in $\mathbb{Z}/3\mathbb{Z}$ equals $1$.
-/

/-- A nonzero modulo 3 sign sum squares to 1. -/
theorem affine_subspace_sign_sum_sq_eq_one
    (N : ℕ) (x : Fin N → ZMod 2)
    (h_sum : ∑ j : Fin N, zmod2_to_zmod3_sign (x j) ≠ 0) :
    (∑ j : Fin N, zmod2_to_zmod3_sign (x j)) ^ 2 = 1 := by
  have h : ∀ y : ZMod 3, y ≠ 0 → y ^ 2 = 1 := by decide
  exact h _ h_sum
