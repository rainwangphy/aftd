import AFTD.Prelude

/-!
# condorcet_rank_shared_moment

Topic: social_choice   Node: f26a2d6cea2c

Provenance: helper lemma. OP-4157, IN-2587. The cutoff bound for adaptive rank transmission at https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/rank_transmission.md and the shared-input diagnostic 74742.

If the shared rank lies below the cutoff on at least .629 of the population, and the conditional CDF of a response there averages at least .6, then the shared rank and three conditionally independent responses all lie below that cutoff with probability at least .135.
-/

lemma condorcet_rank_shared_moment_cubic_le (y : ℝ) (hy : 0 ≤ y) :
    (27:ℝ)/25 * y - 54/125 ≤ y^3 := by
  have h : y^3 - (27/25 * y - 54/125) = (y - 3/5)^2 * (y + 6/5) := by ring
  have hpos : 0 ≤ (y - 3/5)^2 * (y + 6/5) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma condorcet_rank_shared_moment_sum_cubic (k : ℕ) (f : ℕ → ℝ) (p : ∀ x < k, 0 ≤ f x) :
    (27:ℝ)/25 * (∑ x ∈ Finset.range k, f x) - 54/125 * k ≤ ∑ x ∈ Finset.range k, (f x)^3 := by
  have h1 : ∑ x ∈ Finset.range k, (27/25 * f x - 54/125 : ℝ) ≤ ∑ x ∈ Finset.range k, (f x)^3 := by
    apply Finset.sum_le_sum
    intro x hx
    rw [Finset.mem_range] at hx
    exact condorcet_rank_shared_moment_cubic_le (f x) (p x hx)
  have h2 : ∑ x ∈ Finset.range k, (27/25 * f x - 54/125 : ℝ) =
      27/25 * (∑ x ∈ Finset.range k, f x) - 54/125 * k := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  linarith

theorem condorcet_rank_shared_moment (k : ℕ) (u : ℝ) (f : ℕ → ℝ)
    (hu : 0 < u) (hk : 629/1000 ≤ (k:ℝ)*u)
    (p : ∀ x < k, 0 ≤ f x)
    (avg : (3/5:ℝ)*k ≤ ∑ x ∈ Finset.range k, f x) :
    135/1000 ≤ u * ∑ x ∈ Finset.range k, (f x)^3 := by
  have hsum := condorcet_rank_shared_moment_sum_cubic k f p
  have h1 : (27:ℝ)/125 * k ≤ ∑ x ∈ Finset.range k, (f x)^3 := by
    have : (27:ℝ)/125 * k = 27/25 * ((3/5:ℝ)*k) - 54/125 * k := by ring
    linarith
  have h2 : u * ((27:ℝ)/125 * k) ≤ u * ∑ x ∈ Finset.range k, (f x)^3 :=
    mul_le_mul_of_nonneg_left h1 (le_of_lt hu)
  have h3 : (27:ℝ)/125 * (629/1000) ≤ u * ((27:ℝ)/125 * k) := by
    calc (27:ℝ)/125 * (629/1000) ≤ (27:ℝ)/125 * ((k:ℝ)*u) :=
          mul_le_mul_of_nonneg_left hk (by norm_num)
      _ = u * ((27:ℝ)/125 * k) := by ring
  have h4 : (135:ℝ)/1000 ≤ (27:ℝ)/125 * (629/1000) := by norm_num
  linarith
