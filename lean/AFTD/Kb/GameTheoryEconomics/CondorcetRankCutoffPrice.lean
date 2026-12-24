import AFTD.Prelude

/-!
# condorcet_rank_cutoff_price

Topic: social_choice   Node: 29dcf3180ccb

Provenance: helper lemma. OP-4157, IN-2587. The cutoff bound for adaptive rank transmission at https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/rank_transmission.md and the shared-input diagnostic 74742.

Take a cutoff at most 63 percent of the way through a grid of at least a thousand bins. Below it the maximum law has at least .135 mass. Suppose the excess above one uniform bin below the cutoff and the missing mass above the cutoff apart from the last bin sum to at most .003. Then promotions to the next higher bin can carry at least .501 of the total.
-/

theorem condorcet_rank_cutoff_price (n k : ℕ) (u : ℝ) (d : ℕ → ℝ)
    (hk : k < n) (hu : 0 < u) (hn : (n:ℝ)*u = 1)
    (fine : u ≤ 1/1000) (atCut : (k:ℝ)*u ≤ 63/100)
    (mass : 135/1000 ≤ ∑ i ∈ Finset.range k, d i)
    (spare : (∑ i ∈ Finset.range k, max 0 (d i-u)) +
      (∑ i ∈ Finset.Ico k (n-1), max 0 (u-d i)) ≤ 3/1000) :
    501/1000 ≤ ∑ i ∈ Finset.range (n-1), min (d i) u := by
  have hkn : k ≤ n - 1 := Nat.le_sub_one_of_lt hk
  have hsplit : ∑ i ∈ Finset.range (n-1), min (d i) u =
      (∑ i ∈ Finset.range k, min (d i) u) + ∑ i ∈ Finset.Ico k (n-1), min (d i) u := by
    rw [← Finset.sum_range_add_sum_Ico (fun i => min (d i) u) hkn]
  have hmin1 : ∀ i, min (d i) u = d i - max 0 (d i - u) := by
    intro i
    rcases le_total (d i) u with h | h
    · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero]
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h), sub_sub_cancel]
  have hmin2 : ∀ i, min (d i) u = u - max 0 (u - d i) := by
    intro i
    rcases le_total (d i) u with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h), sub_sub_cancel]
    · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  have hsum1 : ∑ i ∈ Finset.range k, min (d i) u =
      (∑ i ∈ Finset.range k, d i) - ∑ i ∈ Finset.range k, max 0 (d i - u) := by
    simp_rw [hmin1]
    rw [Finset.sum_sub_distrib]
  have hsum2 : ∑ i ∈ Finset.Ico k (n-1), min (d i) u =
      (∑ i ∈ Finset.Ico k (n-1), u) - ∑ i ∈ Finset.Ico k (n-1), max 0 (u - d i) := by
    simp_rw [hmin2]
    rw [Finset.sum_sub_distrib]
  have hcard : ∑ i ∈ Finset.Ico k (n-1), u = (((n - 1 - k : ℕ) : ℝ) * u) := by
    simp [Nat.card_Ico]
  have hcast : ((n - 1 - k : ℕ) : ℝ) = (n : ℝ) - 1 - (k : ℝ) := by
    have h1 : 1 ≤ n := by omega
    rw [Nat.cast_sub hkn, Nat.cast_sub h1]
    push_cast
    ring
  have hcard2 : ∑ i ∈ Finset.Ico k (n-1), u = 1 - u - (k : ℝ) * u := by
    rw [hcard, hcast]
    calc ((n : ℝ) - 1 - (k : ℝ)) * u
      _ = (n : ℝ) * u - u - (k : ℝ) * u := by ring
      _ = 1 - u - (k : ℝ) * u := by rw [hn]
  rw [hsplit, hsum1, hsum2, hcard2]
  linarith
