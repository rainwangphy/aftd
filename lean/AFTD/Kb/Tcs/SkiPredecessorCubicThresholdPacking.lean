import AFTD.Prelude
import AFTD.Kb.Tcs.SkiPredecessorLogThresholdBudget
import AFTD.Kb.Tcs.SkiPredecessorThresholdLocalization
import AFTD.Kb.Tcs.C

/-!
# ski_predecessor_cubic_threshold_packing

Topic: online_algorithms   Node: e87b8f0ce7c9

Provenance: helper lemma. AFTD construction for OP-3377, derived from the two scalar recurrences in arXiv:2612.13287, §§6–7, for Conjecture 7.1.

For zero-based predecessor data in SkiTable.Data as in the logarithmic threshold bound, let N be a positive integer. If r≥3−1/(100N)², the number n of noninitial rows is at least N³.
-/

namespace SkiTable
open Finset Real
noncomputable section
set_option maxHeartbeats 1800000

lemma sparse {N : ℕ} {f : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (each : ∀ i < N, f i ≤ t)
    (single : ∀ i j, i < j → j < N → 0 < f i → 0 < f j → False) :
    (∑ i ∈ range N, f i) ≤ t := by
  by_cases h : ∃ i < N, 0 < f i
  · obtain ⟨i,hi,pos⟩ := h
    calc
      _ ≤ ∑ j ∈ range N, if i=j then t else 0 := by
        refine sum_le_sum fun j hj => ?_
        split
        · exact each _ (mem_range.mp hj)
        · rename_i hne
          by_contra! hj'
          rcases lt_or_gt_of_ne hne with lt|gt
          · exact single i j lt (mem_range.mp hj) pos hj'
          exact single j i gt hi hj' pos
      _ = t := by simp [hi]
  push Not at h
  exact (sum_nonpos fun j hj => h _ (mem_range.mp hj)).trans ht

def level (e : ℝ) (i : ℕ) := 1+6*e^2*(i:ℝ)

lemma bounded {e : ℝ} {N i : ℕ} (hp : 0 < e) (scale : e * N = 1/100)
    (hi : i < N) : 1 ≤ level e i ∧ level e i ≤ 1+e := by
  unfold level
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  have h : (i:ℝ) ≤ N := by exact_mod_cast hi.le
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg e), hp,
    congrArg (fun x : ℝ => e*x) scale]

lemma sep {e : ℝ} {i j : ℕ} (h : i < j) : level e i + 6*e^2 ≤ level e j := by
  have le : (i:ℝ)+1 ≤ j := by exact_mod_cast h
  unfold level
  linarith only [mul_le_mul_of_nonneg_left le (sq_nonneg e)]

lemma lowerLog {x : ℝ} (h : 3/2 ≤ x) : 1/4 ≤ log x := by
  have le := log_le_log (show (0:ℝ) < 3/2 by norm_num) h
  have a := log_le_sub_one_of_pos (show (0:ℝ) < (3/2)⁻¹ by norm_num)
  rw [log_inv] at a
  norm_num at a
  linarith

lemma combine {N n : ℕ} {C : ℕ → ℕ → ℝ} {e : ℝ} (scale : e*N = 1/100)
    (budget : ∀ i < N, 1/4 ≤ ∑ j ∈ range n, C i j)
    (cost : ∀ j < n, (∑ i ∈ range N, C i j) ≤ 6*e^2) : N^3 ≤ n := by
  have a := sum_le_sum (s:=range N) fun i hi => budget i (mem_range.mp hi)
  have b := sum_le_sum (s:=range n) fun j hj => cost j (mem_range.mp hj)
  rw [sum_comm (s:=range N) (t:=range n)] at a
  have le := a.trans b
  simp only [sum_const,card_range,nsmul_eq_mul] at le
  have c := mul_le_mul_of_nonneg_right le (sq_nonneg (N:ℝ))
  have nc : 0 ≤ (n:ℝ) := by positivity
  have h : (N:ℝ)^3 ≤ n := by
    linarith only [nc,c,congrArg (fun x : ℝ => (n:ℝ)*x^2) scale]
  exact_mod_cast h

end
end SkiTable

theorem ski_predecessor_cubic_threshold_packing (s : SkiTable.Data)
    (N : ℕ) (np : 0 < N) (hr : 3-(1/(100*(N:ℝ)))^2 ≤ s.r) : N^3 ≤ s.n := by
  let e : ℝ := 1/(100*N)
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast np
  have ep : 0 < e := by unfold e; positivity
  have small : e ≤ 1/100 := by
    unfold e
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have scale : e*N = 1/100 := by
    unfold e
    have pn : 0 < (N:ℝ) := by positivity
    field_simp
  change 3-e^2 ≤ s.r at hr
  let z := SkiTable.level e
  let C := fun i j => SkiTable.charge s.r (z i) (s.A (s.p (j+1))) (s.A (j+1)) (s.D j) (s.D (j+1))
  apply SkiTable.combine (C:=C) scale
  · intro i hi
    obtain ⟨lo,hi'⟩ : 1 ≤ z i ∧ z i ≤ 1+e := SkiTable.bounded ep scale hi
    have k : 3/2 ≤ s.r-z i := by nlinarith
    exact (SkiTable.lowerLog k).trans
      (ski_predecessor_log_threshold_budget s (z i) (by linarith) (by linarith))
  intro j hj
  have act (i : ℕ) (hi : i < N) (pos : 0 < C i j) :
      z i * s.D j < s.A (j+1) ∧ s.A (j+1) ≤ (z i + 6*e^2)*s.D j ∧ C i j ≤ 6*e^2 := by
    obtain ⟨lo,hi'⟩ := SkiTable.bounded ep scale hi
    exact ski_predecessor_threshold_localization ep small hr lo hi' (s.dp j hj.le)
      (s.sorted (Nat.le_succ j) hj) (s.left j hj) pos
  apply SkiTable.sparse (by positivity)
  · intro i hi
    rcases le_or_gt (C i j) 0 with h|h
    · exact h.trans (by positivity)
    exact (act i hi h).2.2
  intro i k ik kn pi pk
  have sep : z i + 6*e^2 ≤ z k := SkiTable.sep ik
  exact (act k kn pk).1.not_ge ((act i (ik.trans kn) pi).2.1.trans
    (mul_le_mul_of_nonneg_right sep (s.dp j hj.le).le))
