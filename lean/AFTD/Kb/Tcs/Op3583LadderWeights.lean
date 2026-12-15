import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AngularLadder
import AFTD.Kb.Tcs.Op3583AngularActionExists
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_ladder_weights

Topic: combinatorics   Node: d70fba820f59

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

In any angular eigenbasis expanding the shifted powers, an angular ladder gives coefficients with constant term one, value D at one and nonnegative Newton tests on the interval from −1 to 1.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem op3583_ladder_weights {p D : ℕ} {d : ℝ} (hd : 2 ≤ d)
    (h : op3583_angular_ladder d p D)
    (H : ℕ → ℝ → ℝ) (h0 : H 0 = fun _ => 1)
    (hact : ∀ m ≤ p, ∀ z A, op3583_angular_action d z A →
      A (H m) = (m:ℝ)*(m+d-2)*H m z)
    (hexp : ∀ m ≤ p, ∀ u : ℝ, (1-u)^m =
      ∑ j ∈ range (m+1), op3583_expansion_coefficient d m j 1 * H (m-j) u) :
    ∃ b : ℕ → ℝ, b p = 1 ∧
      (∑ j ∈ range (p+1), b j * H (p-j) 1) = (D:ℝ) ∧
      ∀ z : ℝ, |z| ≤ 1 → ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), b j * H (p-j) z *
        ∏ l ∈ range k, (((j:ℝ)-l)*(2*p+d-2-j-l)) := by
  obtain ⟨K,c,hc,hD,hstep,hpos,hend⟩ := h
  let a := fun m l : ℕ => if l ≤ m then c m * op3583_expansion_coefficient d m (m-l) 1 else 0
  let b := fun j => ∑ m ∈ range (p+1), a m (p-j)
  have hinit (z : ℝ) : K 0 z = ∑ j ∈ range (p+1), b j * H (p-j) z := by
    rw [hc]
    simp only [b,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    have hm' : m ≤ p := by simpa using hm
    rw [hexp _ hm' z,mul_sum]
    have refl (n : ℕ) (f : ℕ → ℝ) : ∑ j ∈ range (n+1), f (n-j) = ∑ j ∈ range (n+1), f j :=
      sum_range_reflect f (n+1)
    rw [refl p (fun l => a m l * H l z)]
    trans ∑ j ∈ range (m+1), a m j * H j z
    · rw [← refl m (fun l => a m l * H l z)]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ m := by simpa using hj
      simp only [a,if_pos (Nat.sub_le m j),Nat.sub_sub_self hj',mul_assoc]
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    have h : ¬j ≤ m := by simpa using hj
    simp [a,h]
  let M := fun j k : ℕ => ∏ l ∈ range k, (((j:ℝ)-l)*(2*p+d-2-j-l))
  have hf (k : ℕ) (hk : k ≤ p) (z : ℝ) :
      K k z = ∑ j ∈ range (p+1), b j * H (p-j) z * M j k := by
    induction k generalizing z with
    | zero => simpa [M] using hinit z
    | succ k ih =>
      have hK : K k = ∑ j ∈ range (p+1), (b j * M j k) • H (p-j) := by
        ext u
        rw [ih (by omega) u,Finset.sum_apply]
        exact sum_congr rfl fun i _ => by rw [Pi.smul_apply,smul_eq_mul]; ring
      obtain ⟨A,ha⟩ := op3583_angular_action_exists d z
      rw [hstep k hk z A ha,hK,Finset.sum_apply,map_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≤ p := by simpa using hj
      rw [map_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hact _ (by omega) z A ha,Nat.cast_sub hj']
      unfold M
      rw [prod_range_succ]
      ring
  refine ⟨b,?_,(hinit _).symm.trans hD,fun z hz k hk => (hpos k hk z hz).trans_eq (hf k hk z)⟩
  rw [hf p le_rfl 1,sum_eq_single_of_mem p (mem_range.mpr (by omega))] at hend
  · rw [Nat.sub_self,h0,mul_one] at hend
    have hM : M p p = ∏ k ∈ range p, ((p:ℝ)-k)*((p:ℝ)-k+d-2) := by
      exact prod_congr rfl fun k _ => by ring
    rw [hM] at hend
    have hp : 0 < ∏ k ∈ range p, ((p:ℝ)-k)*((p:ℝ)-k+d-2) := by
      refine prod_pos fun k hk => ?_
      have hk' : (k:ℝ) < p := by exact_mod_cast mem_range.mp hk
      exact mul_pos (by linarith) (by linarith)
    exact mul_right_cancel₀ hp.ne' (hend.trans (one_mul _).symm)
  · intro j hj hne
    have hj' := mem_range.mp hj
    have hm : M j p = 0 :=
      prod_eq_zero (mem_range.mpr (show j < p by omega)) (by simp)
    rw [hm,mul_zero]
