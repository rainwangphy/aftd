import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_simplex_tests

Topic: combinatorics   Node: 107471893032

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

For r ≥ 2, assign an excluded color to each of d+1 vertices. A homogeneous simplex and r open affine halfspaces with empty total intersection can be chosen so each vertex passes every test except its excluded one.
-/

set_option maxHeartbeats 1600000

/-- For r ≥ 2, assign an excluded color to each of d+1 vertices. A homogeneous simplex and r open affine halfspaces with empty total intersection can be chosen so each vertex passes every test except its excluded one. -/
theorem alternating_tverberg_simplex_tests {d r : ℕ} (hr : 2 ≤ r) (c : Fin (d+1) → Fin r) :
    ∃ (p : Fin (d+1) → Fin d → ℝ) (L : Fin r → (Fin d → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ),
      is_order_type_homogeneous d (d+1) p ∧ (∀ x, ∃ i, L i x ≤ b i) ∧
      ∀ j i, i ≠ c j → b i < L i (p j) := by
  classical
  let p (j : Fin (d+1)) (a : Fin d) : ℝ := if a.succ=j then 1 else 0
  have hp : is_order_type_homogeneous d (d+1) p := by
    left
    intro f
    have hf (j) : f j = j := f.strictMono.apply_eq
    simp_rw [hf]
    let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => Matrix.vecCons 1 (p j) i
    have hM : M.submatrix Fin.succ Fin.succ = 1 := by
      ext i j
      change Matrix.vecCons (1 : ℝ) (p j.succ) i.succ = (1 : Matrix (Fin d) (Fin d) ℝ) i j
      simp [p, Matrix.one_apply]
    change 0 < M.det
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, hM]
    simp [M,p]
  let A (j : Fin (d+1)) (i : Fin r) : ℝ := 1 - if i=c j then (r:ℝ) else 0
  have hz (j) : ∑ i, A j i = 0 := by simp [A,Finset.sum_sub_distrib]
  let L (i : Fin r) : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ a : Fin d, (A a.succ i - A 0 i) • ContinuousLinearMap.proj a
  have hL (i) (x : Fin d → ℝ) : L i x = ∑ a : Fin d, (A a.succ i - A 0 i) * x a := by
    simp [L]
  refine ⟨p,L,fun i => -(A 0 i),hp,?_,?_⟩
  · intro x
    by_contra! h
    haveI : Nonempty (Fin r) := ⟨⟨0,by omega⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
    have hs : ∑ i, L i x = 0 := by
      simp_rw [hL]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a _
      rw [← Finset.sum_mul,Finset.sum_sub_distrib,hz,hz,sub_zero,zero_mul]
    rw [Finset.sum_neg_distrib, hz, neg_zero, hs] at hlt
    exact lt_irrefl _ hlt
  · intro j i hi
    have ha : A j i = 1 := by simp [A,hi]
    rw [hL]
    cases j using Fin.cases with
    | zero => simp [p,ha]
    | succ j =>
      simp only [p,Fin.succ_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
        if_true,ha]
      linarith
