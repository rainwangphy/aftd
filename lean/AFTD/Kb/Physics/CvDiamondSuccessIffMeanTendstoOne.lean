import AFTD.Prelude
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvDiamondDeficitSandwich

/-!
# cv_diamond_success_iff_mean_tendsto_one

Topic: quantum_mechanics   Node: 37f756ebe43d

Provenance: helper lemma. Helper for OP-3953 on critical leakage in the random diamond recursion, using the continuous-variable parallel rule from arXiv:2612.01750.

For a sequence of real measures starting from a probability law supported in [0,1] and following the independent four-copy diamond recursion, the mean exceeds 17/20 at some finite index if and only if it converges to one.
-/

open MeasureTheory Filter Topology in
theorem cv_diamond_success_iff_mean_tendsto_one (μ : ℕ → MeasureTheory.Measure ℝ)
    (h0 : DiamondLeak.good (μ 0)) (hs : ∀ n, μ (n+1) = DiamondLeak.step (μ n)) :
    (∃ n, 17/20 < DiamondLeak.mean (μ n)) ↔
      Tendsto (fun n => DiamondLeak.mean (μ n)) atTop (𝓝 1) := by
  have hg (n : ℕ) : DiamondLeak.good (μ n) := by
    induction n with
    | zero => exact h0
    | succ n ih => rw [hs]; exact DiamondLeak.nextGood ih
  let x (n : ℕ) := DiamondLeak.mean (μ n)
  have lo (n : ℕ) : 0 ≤ x n := (DiamondLeak.meanBound (hg n)).1
  have hi (n : ℕ) : x n ≤ 1 := (DiamondLeak.meanBound (hg n)).2
  have contract (n : ℕ) (hn : 17/20 ≤ x n) : 1-x (n+1) ≤ (4/5)*(1-x n) := by
    have u := (cv_diamond_deficit_sandwich _ (hg n)).2
    rw [← hs n] at u
    have hd : 0 ≤ 1-x n := sub_nonneg.mpr (hi n)
    have cmp : (1-(x n)^2)^2 ≤ (2*(1-x n))^2 := by
      apply pow_le_pow_left₀
      · nlinarith [lo n,hi n]
      · nlinarith [sq_nonneg (1-x n)]
    refine u.trans ?_
    change 4/3*(1-(x n)^2)^2 ≤ 4/5*(1-x n)
    nlinarith only [cmp,mul_le_mul_of_nonneg_right hn hd]
  constructor
  · rintro ⟨k,hk⟩
    change 17/20 < x k at hk
    have b (n : ℕ) : 17/20 ≤ x (n+k) ∧ 1-x (n+k) ≤ (4/5)^n := by
      induction n with
      | zero =>
        rw [zero_add,pow_zero]
        exact ⟨hk.le,by linarith⟩
      | succ n ih =>
        rw [Nat.succ_add,pow_succ']
        have h := contract (n+k) ih.1
        exact ⟨by linarith [ih.1],h.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))⟩
    have hl : Tendsto (fun n : ℕ => (1:ℝ)-(4/5)^n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(4/5:ℝ)) (by norm_num) (by norm_num))
    change Tendsto x atTop (𝓝 1)
    apply (tendsto_add_atTop_iff_nat k).mp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => by dsimp; linarith only [(b n).2]) (fun n => hi _)
  · intro hh
    exact (hh.eventually (lt_mem_nhds (by norm_num : (17:ℝ)/20 < 1))).exists
