import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# affine_subspace_coord_bound_mod3_sign_sum_base_one

Topic: circuits   Node: f343b9c66e21

Provenance: helper lemma. arXiv:2612.45030 Lemma 2 proof

For $N = 1$, any affine subspace $T$ of dimension $d$ in $(\mathbb{Z}/2\mathbb{Z})^1$ satisfies $3d - 5 \le 1$.
-/

/-- Base case N = 1 of the coordinate bound. -/
theorem affine_subspace_coord_bound_mod3_sign_sum_base_one
    (T : AffineSubspace (ZMod 2) (Fin 1 → ZMod 2))
    (d : ℕ) (hd : Module.finrank (ZMod 2) T.direction = d) :
    (3 : ℤ) * (d : ℤ) - 5 ≤ 1 := by
  have h_le : d ≤ 1 := by
    rw [← hd]
    have h1 := Submodule.finrank_le T.direction
    have h2 : Module.finrank (ZMod 2) (Fin 1 → ZMod 2) = 1 := by simp
    linarith
  omega
