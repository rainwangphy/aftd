import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_kernel_direction

Topic: combinatorics   Node: ea2b6b22f823

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For a table of r affine tests on homogeneous points, mark fewer than (r−1)(d+1) cells. For any set of tracked cells containing at least d+1 rows per column, there is a perturbation vanishing on the marked cells with identically zero sum, nonzero in some tracked cell.
-/

set_option maxHeartbeats 1600000

/-- For a table of r affine tests on homogeneous points, mark fewer than (r−1)(d+1) cells. For any set of tracked cells containing at least d+1 rows per column, there is a perturbation vanishing on the marked cells with identically zero sum, nonzero in some tracked cell. -/
theorem alternating_tverberg_kernel_direction {d m r : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p) (Q : Fin m → Fin r → Prop)
    (hq : ∀ i, ∃ f : Fin (d+1) ↪o Fin m, ∀ j, Q (f j) i)
    (S : Finset (Fin m × Fin r)) (hs : S.card + (d+1) < r*(d+1)) :
    ∃ (G : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ),
      (∀ x, ∑ i, (G i x - a i) = 0) ∧
      (∀ ji ∈ S, G ji.2 (p ji.1) = a ji.2) ∧
      ∃ ji : Fin m × Fin r, Q ji.1 ji.2 ∧ G ji.2 (p ji.1) ≠ a ji.2 := by
  classical
  let v (x : Fin d → ℝ) := Matrix.vecCons (1 : ℝ) x
  let T : (Fin r → Fin (d+1) → ℝ) →ₗ[ℝ] (S → ℝ) × (Fin (d+1) → ℝ) :=
    { toFun := fun u => (fun ji => (u ji.val.2) ⬝ᵥ (v (p ji.val.1)), ∑ i, u i)
      map_add' := by
        intro x y
        ext <;> simp [add_dotProduct, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext <;> simp [smul_dotProduct,Finset.smul_sum,Finset.mul_sum] }
  have hne : ¬Function.Injective T := by
    intro inj
    have h := T.finrank_le_finrank_of_injective inj
    simp [Module.finrank_prod,Module.finrank_pi_fintype] at h
    omega
  obtain ⟨u,hu,h0⟩ : ∃ u, T u = 0 ∧ u ≠ 0 := by
    by_contra! h
    apply hne
    intro x y he
    exact sub_eq_zero.mp (h _ (by rw [map_sub,he,sub_self]))
  have hu1 : ∀ z : S, u z.val.2 ⬝ᵥ v (p z.val.1) = 0 := fun z =>
    congrFun (congrArg Prod.fst hu) z
  have hu2 : ∑ i, u i = 0 := congrArg Prod.snd hu
  let G (i : Fin r) : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin d, (u i j.succ) • ContinuousLinearMap.proj j
  have ev (i) (x) : G i x - -(u i 0) = u i ⬝ᵥ v x := by
    simp [G,dotProduct,Fin.sum_univ_succ,v,add_comm]
  refine ⟨G,fun i => -u i 0,?_,?_,?_⟩
  · intro x
    simp_rw [ev]
    rw [← sum_dotProduct,hu2,zero_dotProduct]
  · intro ji hj
    exact sub_eq_zero.mp ((ev _ _).trans (hu1 ⟨ji,hj⟩))
  · by_contra! h
    apply h0
    funext i
    obtain ⟨f,hf⟩ := hq i
    let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => v (p (f j)) i
    have unit : IsUnit M.det := by
      apply isUnit_iff_ne_zero.mpr
      rcases hp with pos|neg
      · exact (pos f).ne'
      · exact (neg f).ne
    apply Matrix.vecMul_injective_of_isUnit (M.isUnit_iff_isUnit_det.mpr unit)
    change Matrix.vecMul (u i) M = Matrix.vecMul 0 M
    rw [Matrix.zero_vecMul]
    funext j
    change u i ⬝ᵥ v (p (f j)) = 0
    rw [← ev]
    exact sub_eq_zero.mpr (h (f j,i) (hf j))
