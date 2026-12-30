import AFTD.Prelude

/-!
# prophet_telescoping_weights_sum

Topic: online_algorithms   Node: e1adc31c626c

Provenance: helper lemma. arXiv:2612.41760 Lemma 2.2

For natural numbers $n \ge 2$ and $k$ with $k + 2 \le n$, let $r = 1 - 1/n \in \mathbb{R}$ and $\beta(j) = \frac{1}{n} r^{n-j}$. Then $r^{n-k} + \sum_{j = k + 1}^n \beta(j) = 1$.
-/

open Finset in
/-- The suffix weights sum to 1: r^(n-k) + ∑_{j=k+1}^n β_j = 1. -/
theorem prophet_telescoping_weights_sum (n k : ℕ) (hn : 2 ≤ n) (hk : k + 2 ≤ n) :
    let r : ℝ := 1 - 1 / (n : ℝ)
    let β : ℕ → ℝ := fun j => (1 / (n : ℝ)) * r ^ (n - j)
    r ^ (n - k) + ∑ j ∈ Icc (k + 1) n, β j = 1 := by
  intro r β
  have hr : 1 / (n : ℝ) = 1 - r := by
    dsimp [r]
    ring
  have h_reflect : ∑ j ∈ Icc (k + 1) n, r ^ (n - j) = ∑ j ∈ range (n - k), r ^ j := by
    change ∑ j ∈ Ico (k + 1) (n + 1), r ^ (n - j) = ∑ j ∈ range (n - k), r ^ j
    have h := sum_Ico_reflect (fun j => r ^ j) (k + 1) (m := n + 1) (n := n) le_rfl
    rw [tsub_self, Nat.add_sub_add_right, Nat.Ico_zero_eq_range] at h
    exact h
  have h_sum : ∑ j ∈ Icc (k + 1) n, β j = 1 - r ^ (n - k) := by
    dsimp only [β]
    rw [hr, ← mul_sum, h_reflect, mul_neg_geom_sum]
  rw [h_sum, add_sub_cancel]
