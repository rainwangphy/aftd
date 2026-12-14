import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleQuarticLogDeficit
import AFTD.Kb.Physics.PerfectCradleSquareRootGapBudget
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain

/-!
# perfect_cradle_long_chain_dispersion_upper

Topic: classical_mechanics   Node: 7708e775d967

Provenance: original. Related work: AFTD partial result for OP-3551, proposed by AFTD on arXiv:2008.01685, Sections III–V. The paper reconstructs chains with given odd gaps. The new upper bound matches the powers of N and D of the universal obstruction perfect_cradle_long_chain_dispersion in their common range.

Let N = n+1 ≥ 2 and D ≥ 3 odd be integers with N² ≥ D⁷. There exists a perfect symmetric chain of N positive masses with odd gaps at most D such that, with cᵢ = 1/kᵢ, the sum over all masses of (√(mᵢ/mean m)−1)² plus the sum over all compliances of (√(cᵢ/mean c)−1)² is at most 2·10⁴⁵ N/D⁴.
-/

theorem perfect_cradle_long_chain_dispersion_upper(n D : ℕ) (hn : 1 ≤ n) (odd : Odd D)
    (hd : 3 ≤ D) (big : D^7 ≤ (n+1)^2) :
    ∃ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ),
      is_odd_gap_symmetric_spring_chain n D m k ∧
      (D:ℝ)^4*((∑ i, (Real.sqrt (m i/CradleWave.avg m)-1)^2) +
        ∑ i, (Real.sqrt ((k i)⁻¹/CradleWave.avg (fun j => (k j)⁻¹))-1)^2)
          ≤ 2*10^45*((n:ℝ)+1) := by
  let L := n/D^2+1
  have dp := odd.pos
  have pd : 0 < (D:ℝ) := by exact_mod_cast dp
  have k : D^2 ≤ n+1 := by
    have e : (D^2)^2 ≤ (n+1)^2 := by
      rw [←pow_mul]
      exact (Nat.pow_le_pow_right dp (by decide : 2*2 ≤ 7)).trans big
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by omega) e
  have l : n+1 ≤ D^2*L := Nat.lt_mul_div_succ n (by positivity)
  have u : D^2*L ≤ 2*(n+1) := by
    unfold L
    rw [mul_add,mul_one,mul_comm (D^2) (n/D^2)]
    have e := Nat.div_mul_le_self n (D^2)
    omega
  have t : D*(n+1) ≤ L^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (D^2)^3 by positivity)
    calc
      _ = D^7*(n+1) := by ring
      _ ≤ (n+1)^2*(n+1) := Nat.mul_le_mul_right _ big
      _ = (n+1)^3 := by ring
      _ ≤ (D^2*L)^3 := Nat.pow_le_pow_left l _
      _ = _ := by ring
  obtain ⟨m,k,h,e⟩ := perfect_cradle_quartic_log_deficit n D L hn odd hd (by unfold L;positivity) l t
  refine ⟨m,k,h,?_⟩
  let c := fun i => (k i)⁻¹
  have hp : ∀ i, 0 < c i := fun i => inv_pos.mpr (h.2.1 i)
  have pm := CradleWave.mean_pos (show 0 < n+1 by omega) h.1
  have pc := CradleWave.mean_pos hn hp
  have z : 0 < ∏ i, m i := Finset.prod_pos (fun i _ => h.1 i)
  have y : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hp i)
  have eq : CradleWave.avg m = (∑ i, m i)/((n:ℝ)+1) := by simp [CradleWave.avg]
  rw [←eq] at e
  change (CradleWave.avg m)^(n+1) * (CradleWave.avg c)^n ≤
    Real.exp (10^45*(L:ℝ)/D^2)*((∏ i, m i) * ∏ i, c i) at e
  have v := Real.log_le_log (by positivity) e
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul
    (Real.exp_pos _).ne' (by positivity),Real.log_exp,Real.log_mul z.ne' y.ne'] at v
  have a : CradleWave.loss m + CradleWave.loss c ≤ 10^45*(L:ℝ)/D^2 := by
    unfold CradleWave.loss;linarith only [v]
  have r := (add_le_add (CradleWave.dispersion (by omega : 0 < n+1) h.1)
    (CradleWave.dispersion hn hp)).trans a
  refine (mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ (D:ℝ)^4)).trans ?_
  have s : (D:ℝ)^2*L ≤ 2*((n:ℝ)+1) := by exact_mod_cast u
  rw [show (D:ℝ)^4*(10^45*(L:ℝ)/D^2) = 10^45*((D:ℝ)^2*L) by field_simp]
  linarith only [s]
