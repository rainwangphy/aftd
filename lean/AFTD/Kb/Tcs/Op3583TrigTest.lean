import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AutocorrelationNonneg
import AFTD.Kb.Tcs.Op3583PlanarComparison

/-!
# op3583_trig_test

Topic: combinatorics   Node: 0be4a2ebf0c4

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

At every step k from zero through p the symmetric Fourier polynomial with the planar test coefficients of degree p−k is nonnegative everywhere.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_trig_test (p k : ℕ) (hk : k ≤ p) (θ : ℝ) :
    let t := op3583_planar_test k (p-k)
    0 ≤ 2*(∑ l ∈ range (p+1), t l * Real.cos (l*θ)) - t 0 := by
  let φ : (ℕ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun t => 2*(∑ l ∈ range (p+1), t l * Real.cos (l*θ)) - t 0
      map_add' := by intro f g; simp only [Pi.add_apply,add_mul,sum_add_distrib]; ring
      map_smul' := by
        intro c f
        simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
        ring }
  by_cases h : k = 0
  · subst k
    let v := fun i : ℕ => if i ≤ p then (1:ℝ) else 0
    have h1 (j : ℕ) : op3583_rising 1 j = 1 := by
      unfold op3583_rising
      exact prod_eq_one fun i _ => by rw [add_comm,div_self (by positivity)]
    have he : op3583_planar_test 0 p = fun l => ∑ i ∈ range (p+1), v i * v (i+l) := by
      ext l
      simp only [op3583_planar_test,op3583_slice,zero_add,add_zero,h1,one_mul]
      by_cases hl : l ≤ p
      · rw [if_pos hl,mul_one]
        have hh : (p:ℝ)+1-l = ∑ _i ∈ range (p+1-l), (1:ℝ) := by
          simp [Nat.cast_sub (show l ≤ p+1 by omega)]
        rw [hh]
        trans ∑ i ∈ range (p+1-l), v i*v (i+l)
        · apply sum_congr rfl
          intro i hi
          have := mem_range.mp hi
          simp [v,show i ≤ p by omega,show i+l ≤ p by omega]
        exact sum_subset (range_mono (Nat.sub_le _ _)) fun i _ hi => by
          simp only [mem_range,not_lt] at hi
          simp [v,show ¬ i+l ≤ p by omega]
      rw [if_neg hl,mul_zero]
      exact (sum_eq_zero fun i _ => by simp [v,show ¬ i+l ≤ p by omega]).symm
    simp only [Nat.cast_zero,Nat.sub_zero,he]
    exact op3583_autocorrelation_nonneg θ p p le_rfl v (fun i hi => if_neg (not_le.mpr hi))
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have h2 : (k:ℝ) = 1 ∨ (2:ℝ) ≤ k := by
    rcases (show k = 1 ∨ 2 ≤ k by omega) with e|e
    · left; exact_mod_cast e
    · right; exact_mod_cast e
  apply op3583_planar_comparison k h1 h2 (p-k) φ
  intro j hj v hv g _
  exact op3583_autocorrelation_nonneg θ p j (by omega) v hv
