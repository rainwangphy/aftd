import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleWindowLogDeficit
import AFTD.Kb.Physics.PerfectCradleSquareRootGapBudget
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainContrastLeIff

/-!
# perfect_cradle_window_gap_budget

Topic: classical_mechanics   Node: 02213875bacc

Provenance: original. Related work: AFTD partial result for OP-3551, proposed here on arXiv:2008.01685, Sections III–V. The paper reconstructs positive mirror chains with prescribed odd gaps. Heuristic perturbations of spin-chain spectra appear in arXiv:0903.4274, p. 5. The earlier AFTD square-root estimate uses N in place of L with different constants. This result allows D much smaller than the square root of N, at a rate still depending on the length.

For any natural numbers n ≥ 1, L ≥ 1 and odd D ≥ 16384 satisfying n+1 ≤ DL, D(n+1) ≤ L³ and 3200√L ≤ D, there exist n+1 positive masses m and n positive spring constants k forming a reflection-symmetric free chain with frequencies starting at zero and odd integer gaps at most D. The maximum of the largest-to-smallest mass ratio and the largest-to-smallest spring constant ratio is at most 1 + 6400√L/D.
-/

theorem perfect_cradle_window_gap_budget(n D L : ℕ) (hn : 1 ≤ n) (odd : Odd D)
    (hd : 16384 ≤ D) (pl : 0 < L) (hl : n+1 ≤ D*L) (hL : D*(n+1) ≤ L^3)
    (budget : 3200 * Real.sqrt L ≤ D) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      spring_chain_contrast m k ≤ 1 + 6400 * Real.sqrt L / D := by
  have pd : 0 < (D:ℝ) := by exact_mod_cast odd.pos
  obtain ⟨m,k,h,est⟩ := perfect_cradle_window_log_deficit n D L hn odd hd pl hl hL
  refine ⟨m,k,h,?_⟩
  let c := fun i => (k i)⁻¹
  have hp : ∀ i, 0 < c i := fun i => inv_pos.mpr (h.2.1 i)
  have pm := CradleWave.mean_pos (show 0 < n+1 by omega) h.1
  have pc := CradleWave.mean_pos hn hp
  have z : 0 < ∏ i, m i := Finset.prod_pos (fun i _ => h.1 i)
  have y : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hp i)
  let a := 800 * Real.sqrt L / D
  have pa : 0 ≤ a := by unfold a; positivity
  have ha : a ≤ 1/4 := by unfold a; rw [div_le_iff₀ pd]; linarith
  have l : CradleWave.loss m + CradleWave.loss c ≤ a^2 := by
    have eq : CradleWave.avg m = (∑ i, m i)/((n:ℝ)+1) := by simp [CradleWave.avg]
    rw [←eq] at est
    change (CradleWave.avg m)^(n+1) * (CradleWave.avg c)^n ≤
      Real.exp (626384*(L:ℝ)/D^2)*((∏ i, m i) * ∏ i, c i) at est
    have e := Real.log_le_log (by positivity) est
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul
        (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_mul z.ne' y.ne'] at e
    have b : 626384*(L:ℝ)/D^2 ≤ a^2 := by
      unfold a
      rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    unfold CradleWave.loss
    linarith only [e,b]
  have q : 1+6400 * Real.sqrt L / D = 1+8*a := by unfold a;ring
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
