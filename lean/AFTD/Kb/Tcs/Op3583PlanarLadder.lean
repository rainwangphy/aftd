import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583TrigTest
import AFTD.Kb.Tcs.Op3583CircleModes
import AFTD.Kb.Tcs.Op3583TrigStep
import AFTD.Kb.Tcs.Op3583AngularLadder
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_planar_ladder

Topic: combinatorics   Node: 8c2a572a7045

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

For every natural p the angular ladder in dimension two exists with D = p+1.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_planar_ladder (p : ℕ) : op3583_angular_ladder 2 p (p+1) := by
  obtain ⟨H,hcos,hact,hex⟩ := op3583_circle_modes p
  let t := fun k : ℕ => op3583_planar_test (k:ℝ) (p-k)
  let b := fun k : ℕ => (∏ i ∈ range k, ((i:ℝ)+1)^2) / ((p:ℝ)+1)
  let w := fun k l : ℕ => b k * t k l * (if l = 0 then 1 else 2)
  let K := fun k : ℕ => ∑ l ∈ range (p+1), w k l • H l
  have he (k : ℕ) (θ : ℝ) : K k (Real.cos θ) = b k *
      (2*(∑ l ∈ range (p+1), t k l * Real.cos (l*θ)) - t k 0) := by
    have hw (l : ℕ) : (w k l • H l) (Real.cos θ) =
        b k * (2*(t k l*Real.cos (l*θ)) - (if l = 0 then t k 0 else 0)) := by
      simp only [Pi.smul_apply,smul_eq_mul,w,hcos]
      by_cases hl : l = 0
      · rw [hl,if_pos rfl,if_pos rfl,Nat.cast_zero,zero_mul,Real.cos_zero]; ring
      rw [if_neg hl,if_neg hl]; ring
    unfold K
    rw [Finset.sum_apply]
    simp_rw [hw]
    rw [← mul_sum,sum_sub_distrib,← mul_sum]
    simp
  have htop (l) (hl : l ≤ p) : t 0 l = (p:ℝ)+1-l := by
    have h1 (j : ℕ) : op3583_rising 1 j = 1 := by
      unfold op3583_rising
      exact prod_eq_one fun i _ => by rw [add_comm,div_self (by positivity)]
    simp [t,op3583_planar_test,op3583_slice,hl,h1]
  have hc : ∀ j, ∃ c : ℕ → ℝ, j ≤ p → ∀ u, H j u = ∑ l ∈ range (p+1), c l * (1-u)^l := by
    intro j
    by_cases hj : j ≤ p
    · obtain ⟨c,hc⟩ := hex j hj
      exact ⟨c,fun _ => hc⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose c hc using hc
  refine ⟨K,(fun i => ∑ j ∈ range (p+1), w 0 j*c j i),?_,?_,?_,?_,?_⟩
  · intro u
    unfold K
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [hc j (by simpa using hj),mul_sum]
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  · have ht : 2 * ∑ l ∈ range (p+1), t 0 l = ((p:ℝ)+1)*((p:ℝ)+2) := by
      rw [two_mul]
      conv_lhs =>
        rhs
        rw [← sum_range_reflect (t 0) (p+1)]
      rw [← sum_add_distrib]
      trans ∑ _l ∈ range (p+1), ((p:ℝ)+2)
      · apply sum_congr rfl
        intro l hl
        have hl' : l ≤ p := by simpa using hl
        rw [htop _ hl',Nat.add_sub_cancel,htop _ (Nat.sub_le _ _),Nat.cast_sub hl']
        ring
      simp; ring
    have h := he 0 0
    simp only [Real.cos_zero,mul_zero,mul_one] at h
    rw [h,ht,htop 0 (by omega)]
    simp only [b,range_zero,prod_empty,Nat.cast_zero,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  · intro k hk z A ha
    have hb : b (k+1) = b k*((k:ℝ)+1)^2 := by
      unfold b
      rw [prod_range_succ]; ring
    have hw (j) : w (k+1) j =
        (((p:ℝ)-k)*((p:ℝ)-k+2-2)-(j:ℝ)^2)*w k j := by
      have hi := op3583_trig_step k (p-(k+1)) j
      rw [show p-(k+1)+1 = p-k by omega,Nat.cast_sub hk,Nat.cast_succ] at hi
      unfold w t
      rw [hb,Nat.cast_add,Nat.cast_one]
      linear_combination -(b k * (if j = 0 then (1:ℝ) else 2)) * hi
    unfold K
    rw [Finset.sum_apply,Finset.sum_apply,map_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hw,hact j z A ha]
    ring
  · intro k hk z hz
    obtain ⟨hl,hr⟩ := abs_le.mp hz
    rw [← Real.cos_arccos hl hr,he]
    exact mul_nonneg (by unfold b; positivity) (op3583_trig_test p k hk _)
  · have h := he p 0
    simp only [Real.cos_zero,mul_zero,mul_one] at h
    rw [h,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · have ht : t p 0 = (p:ℝ)+1 := by simp [t,op3583_planar_test,op3583_slice,op3583_rising]
      rw [ht]
      unfold b
      rw [show 2*((p:ℝ)+1)-((p:ℝ)+1) = (p:ℝ)+1 by ring,div_mul_cancel₀ _ (by positivity)]
      rw [← prod_range_reflect (fun i => ((i:ℝ)+1)^2) p]
      apply prod_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [Nat.cast_sub (by omega : i ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
      ring
    intro i _ hne
    simp [t,op3583_planar_test,op3583_slice,hne]
