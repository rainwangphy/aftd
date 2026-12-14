import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleQuarticLogDeficit
import AFTD.Kb.Physics.PerfectCradleSquareRootGapBudget
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain

/-!
# perfect_cradle_quartic_gap_budget

Topic: classical_mechanics   Node: 82fed40c2355

Provenance: original. Related work: AFTD partial result for OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V. AFTD previously obtained contrast tending to one for N=o(D³). The balanced pole construction reaches N=o(D⁴) by taking L to be the ceiling of max(N/D²,(DN)^(1/3)). This does not give the uniform O(1/D) rate.

For integers n ≥ 1, odd D ≥ 3 and L ≥ 1, suppose n+1 ≤ D²L, D(n+1) ≤ L³ and 4·10²³ √L ≤ D. There exists a reflection-symmetric positive free chain of n+1 masses with odd integer frequency gaps at most D and both mass and spring ratios at most 1 + 8·10²³ √L/D.
-/

theorem perfect_cradle_quartic_gap_budget(n D L : ℕ) (hn : 1 ≤ n) (odd : Odd D)
    (hd : 3 ≤ D) (pl : 0 < L) (hl : n+1 ≤ D^2*L) (hL : D*(n+1) ≤ L^3)
    (budget : 4*10^23 * Real.sqrt L ≤ D) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1 + 8*10^23 * Real.sqrt L / D := by
  have pd : 0 < (D:ℝ) := by exact_mod_cast odd.pos
  obtain ⟨m,k,h,est⟩ := perfect_cradle_quartic_log_deficit n D L hn odd hd pl hl hL
  refine ⟨m,k,h,?_⟩
  let c := fun i => (k i)⁻¹
  have hp : ∀ i, 0 < c i := fun i => inv_pos.mpr (h.2.1 i)
  have pm := CradleWave.mean_pos (show 0 < n+1 by omega) h.1
  have pc := CradleWave.mean_pos hn hp
  have z : 0 < ∏ i, m i := Finset.prod_pos (fun i _ => h.1 i)
  have y : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hp i)
  let a := 10^23 * Real.sqrt L / D
  have pa : 0 ≤ a := by unfold a; positivity
  have ha : a ≤ 1/4 := by unfold a; rw [div_le_iff₀ pd]; linarith
  have l : CradleWave.loss m + CradleWave.loss c ≤ a^2 := by
    have eq : CradleWave.avg m = (∑ i, m i)/((n:ℝ)+1) := by simp [CradleWave.avg]
    rw [←eq] at est
    change (CradleWave.avg m)^(n+1) * (CradleWave.avg c)^n ≤
      Real.exp (10^45*(L:ℝ)/D^2)*((∏ i, m i) * ∏ i, c i) at est
    have e := Real.log_le_log (by positivity) est
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul
        (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_mul z.ne' y.ne'] at e
    have b : 10^45*(L:ℝ)/D^2 ≤ a^2 := by
      unfold a
      rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    unfold CradleWave.loss
    linarith only [e,b]
  have q : 1+8*10^23 * Real.sqrt L / D = 1+8*a := by unfold a;ring
  rw [spring_chain_contrast_le_iff m k h.1 h.2.1,q]
  constructor
  · exact CradleWave.pair (by omega) h.1 pa ha (by linarith [CradleWave.loss_nonneg hn hp])
  · intro i j
    have b := CradleWave.pair hn hp pa ha
      (by linarith [CradleWave.loss_nonneg (show 0 < n+1 by omega) h.1]) j i
    unfold c at b
    have p := h.2.1 i
    have v := h.2.1 j
    field_simp at b
    linarith
