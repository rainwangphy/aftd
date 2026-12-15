import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583DdStep
import AFTD.Kb.Tcs.Op3583Dd

/-!
# op3583_dd_mul

Topic: combinatorics   Node: b70ed31a04d3

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

The divided difference of a product on increasing nodes is the sum over all cuts of the product of the two divided differences, with both intervals including the cut.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem op3583_dd_mul (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j) (f g : ℕ → ℝ)
    (i n : ℕ) (h : i + n ≤ p) :
    op3583_dd x n i (fun l => f l * g l) =
      ∑ k ∈ range (n+1), op3583_dd x k i f * op3583_dd x (n-k) (i+k) g := by
  induction n generalizing i with
  | zero => simp [op3583_dd]
  | succ n ih =>
    have h' : i+n+1 ≤ p := by omega
    apply mul_right_cancel₀ (sub_pos.mpr (hx i (i+n+1) (by omega) h')).ne'
    rw [op3583_dd_step x p hx _ i n h',ih _ (by omega),ih _ (by omega)]
    let a := fun k => op3583_dd x k i f * op3583_dd x (n+1-k) (i+k) g
    have split : (∑ k ∈ range (n+1+1), a k) * (x (i+n+1) - x i) =
        (∑ k ∈ range (n+1+1), a k * (x (i+n+1) - x (i+k))) +
        ∑ k ∈ range (n+1+1), a k * (x (i+k) - x i) := by
      rw [sum_mul,← sum_add_distrib]
      apply sum_congr rfl
      intros
      ring
    rw [split, sum_range_succ (fun k => a k * (x (i+n+1) - x (i+k))),
      sum_range_succ' (fun k => a k * (x (i+k) - x i))]
    simp only [← Nat.add_assoc, sub_self, mul_zero, add_zero]
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have hf := op3583_dd_step x p hx f i k (by omega)
    have hg := op3583_dd_step x p hx g (i+k) (n-k) (by omega)
    rw [show i+k+(n-k)+1=i+n+1 by omega] at hg
    dsimp only [a]
    rw [show n+1-k=n-k+1 by omega, show n+1-(k+1)=n-k by omega,
      show i+(k+1)=i+k+1 by omega, show i+1+k=i+k+1 by omega]
    linear_combination -(op3583_dd x (n-k) (i+k+1) g)*hf - (op3583_dd x k i f)*hg
