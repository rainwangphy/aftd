import AFTD.Prelude

/-!
# hypermetric_two_block_cnd

Topic: combinatorics   Node: 409bedc53acd

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

The 5×5 hollow matrix A with off-diagonal entry 1/2 within indices 0 and 1, 3/2 within 2,3,4, and 1 between these two blocks is strictly conditionally negative definite.
-/

open Finset in
theorem hypermetric_two_block_cnd :
    let A : Fin 5 → Fin 5 → ℝ := ![![0,1/2,1,1,1],![1/2,0,1,1,1],![1,1,0,3/2,3/2],![1,1,3/2,0,3/2],![1,1,3/2,3/2,0]]
    ∀ v : Fin 5 → ℝ, v ≠ 0 → (∑ i, v i) = 0 → (∑ i, ∑ k, v i * v k * A i k) < 0 := by
  intro A v ne h
  have e : (∑ i, ∑ k, v i * v k * A i k) =
      (∑ i, v i)^2 - ((v 0)^2+(v 1)^2+(v 0+v 1)^2+
      (v 2-v 3)^2+(v 3-v 4)^2+(v 2-v 4)^2)/2 := by
    norm_num [A, Fin.sum_univ_succ]
    simp only [show v (Fin.succ 2) = v 3 by rfl,
      show v (Fin.succ (Fin.succ 2)) = v 4 by rfl]
    ring
  rw [e,h]
  have p : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 - v 3 ≠ 0 ∨ v 3 - v 4 ≠ 0 := by
    by_contra! c
    apply ne
    norm_num [Fin.sum_univ_five] at h
    ext i
    fin_cases i
    · exact c.1
    · exact c.2.1
    · exact (show v 2 = 0 by linarith)
    · exact (show v 3 = 0 by linarith)
    · exact (show v 4 = 0 by linarith)
  rcases p with p|p|p|p <;> linarith only [sq_pos_of_ne_zero p,sq_nonneg (v 0),sq_nonneg (v 1),
    sq_nonneg (v 0+v 1),sq_nonneg (v 2-v 3),sq_nonneg (v 3-v 4),sq_nonneg (v 2-v 4)]
