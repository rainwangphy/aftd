import AFTD.Prelude

/-!
# condorcet_rank_descending_prices

Topic: social_choice   Node: e885a58328d8

Provenance: helper lemma. OP-4157, IN-2610. Needed to bound the price after conditional replication of two shared inputs for condorcet_four_opposition_of_rank_calibration. See state/campaigns/condorcet_four_tools/direct_profiles.md and the dual estimate in experiments 75270 and 75273.

For nonnegative decreasing prices on the integer interval from lo to n exclusive, weights with every initial sum at most the length times h have price-weighted sum at most that for constant weight h.
-/

private lemma condorcet_rank_descending_prices_aux (N : ℕ) (p d : ℕ → ℝ)
    (p_nonneg : ∀ i < N, 0 ≤ p i)
    (p_down : ∀ i, i + 1 < N → p (i+1) ≤ p i)
    (d_budget : ∀ m ≤ N, (∑ i ∈ Finset.range m, d i) ≤ 0) :
    (∑ i ∈ Finset.range N, p i * d i) ≤ 0 := by
  induction N generalizing p d with
  | zero =>
      simp
  | succ N ih =>
      let q : ℕ → ℝ := fun i => p i - p N
      have hanti : ∀ i j, i ≤ j → j < N + 1 → p j ≤ p i := by
        intro i j hij hj
        induction j with
        | zero =>
            have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
            subst hi0
            exact le_rfl
        | succ j ihj =>
            by_cases hEq : i = j + 1
            · subst hEq
              exact le_rfl
            · have hi_le_j : i ≤ j := by omega
              exact le_trans (p_down j (by omega)) (ihj hi_le_j (by omega))
      have hq_nonneg : ∀ i < N, 0 ≤ q i := by
        intro i hi
        dsimp [q]
        have hi_le_N : i ≤ N := by omega
        have hle := hanti i N hi_le_N (Nat.lt_succ_self N)
        linarith
      have hq_down : ∀ i, i + 1 < N → q (i + 1) ≤ q i := by
        intro i hi
        dsimp [q]
        have h := p_down i (by omega)
        linarith
      have hq_budget : ∀ m ≤ N, (∑ i ∈ Finset.range m, d i) ≤ 0 := by
        intro m hm
        exact d_budget m (by omega)
      have hq := ih q d hq_nonneg hq_down hq_budget
      have hlast : p N * (∑ i ∈ Finset.range (N+1), d i) ≤ 0 := by
        have hsum := d_budget (N+1) le_rfl
        have hpN : 0 ≤ p N := p_nonneg N (Nat.lt_succ_self N)
        exact mul_nonpos_of_nonneg_of_nonpos hpN hsum
      have hidentity : (∑ i ∈ Finset.range (N+1), p i * d i)
          = (∑ i ∈ Finset.range N, q i * d i)
            + p N * (∑ i ∈ Finset.range (N+1), d i) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        dsimp [q]
        have hsumq : (∑ i ∈ Finset.range N, (p i - p N) * d i)
            = (∑ i ∈ Finset.range N, p i * d i) - p N * (∑ i ∈ Finset.range N, d i) := by
          calc
            (∑ i ∈ Finset.range N, (p i - p N) * d i)
                = ∑ i ∈ Finset.range N, (p i * d i - p N * d i) := by
                  congr 1
                  ext i
                  ring
            _ = (∑ i ∈ Finset.range N, p i * d i) - ∑ i ∈ Finset.range N, p N * d i := by
                  exact Finset.sum_sub_distrib (fun i => p i * d i) (fun i => p N * d i)
            _ = (∑ i ∈ Finset.range N, p i * d i) - p N * (∑ i ∈ Finset.range N, d i) := by
                  rw [Finset.mul_sum]
        rw [hsumq]
        ring
      rw [hidentity]
      exact add_nonpos hq hlast

theorem condorcet_rank_descending_prices (lo n : ℕ) (ln : lo ≤ n) (h : ℝ)
    (price weight : ℕ → ℝ)
    (nonneg : ∀ i ∈ Finset.Ico lo n, 0 ≤ price i)
    (down : ∀ i, lo ≤ i → i+1 < n → price (i+1) ≤ price i)
    (budget : ∀ m, lo ≤ m → m ≤ n → (∑ i ∈ Finset.Ico lo m, weight i) ≤ ((m:ℝ)-lo)*h) :
    (∑ i ∈ Finset.Ico lo n, price i * weight i) ≤ (∑ i ∈ Finset.Ico lo n, price i * h) := by
  let N := n - lo
  let p : ℕ → ℝ := fun k => price (lo + k)
  let d : ℕ → ℝ := fun k => weight (lo + k) - h
  have hp_nonneg : ∀ k < N, 0 ≤ p k := by
    intro k hk
    dsimp [p, N] at hk ⊢
    exact nonneg (lo + k) (Finset.mem_Ico.mpr ⟨Nat.le_add_right lo k, by omega⟩)
  have hp_down : ∀ k, k + 1 < N → p (k + 1) ≤ p k := by
    intro k hk
    dsimp [p, N] at hk ⊢
    have h := down (lo + k) (Nat.le_add_right lo k) (by omega)
    simpa [Nat.add_assoc] using h
  have hd_budget : ∀ m ≤ N, (∑ k ∈ Finset.range m, d k) ≤ 0 := by
    intro m hm
    have hsum := budget (lo + m) (Nat.le_add_right lo m) (by dsimp [N] at hm; omega)
    have hIco := Finset.sum_Ico_eq_sum_range weight lo (lo + m)
    have hrange : (lo + m) - lo = m := Nat.add_sub_cancel_left lo m
    rw [hrange] at hIco
    have hsum' : (∑ k ∈ Finset.range m, weight (lo + k)) ≤ (m : ℝ) * h := by
      have : ((lo + m : ℕ) : ℝ) - (lo : ℝ) = (m : ℝ) := by push_cast; ring
      rw [this] at hsum
      rwa [hIco] at hsum
    have hd_eq : (∑ k ∈ Finset.range m, d k)
        = (∑ k ∈ Finset.range m, weight (lo + k)) - (m : ℝ) * h := by
      dsimp [d]
      rw [Finset.sum_sub_distrib]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hd_eq]
    linarith
  have hmain := condorcet_rank_descending_prices_aux N p d hp_nonneg hp_down hd_budget
  have hL : (∑ i ∈ Finset.Ico lo n, price i * weight i)
      = ∑ k ∈ Finset.range N, p k * weight (lo + k) := by
    rw [Finset.sum_Ico_eq_sum_range (fun i => price i * weight i) lo n]
  have hR : (∑ i ∈ Finset.Ico lo n, price i * h)
      = ∑ k ∈ Finset.range N, p k * h := by
    rw [Finset.sum_Ico_eq_sum_range (fun i => price i * h) lo n]
  have hsplit : (∑ k ∈ Finset.range N, p k * d k)
      = (∑ k ∈ Finset.range N, p k * weight (lo + k))
        - (∑ k ∈ Finset.range N, p k * h) := by
    dsimp [d]
    calc
      (∑ k ∈ Finset.range N, p k * (weight (lo + k) - h))
          = ∑ k ∈ Finset.range N, (p k * weight (lo + k) - p k * h) := by
            congr 1
            ext k
            ring
      _ = (∑ k ∈ Finset.range N, p k * weight (lo + k))
            - ∑ k ∈ Finset.range N, p k * h := by
            exact Finset.sum_sub_distrib _ _
  rw [hL, hR]
  have hdiff : (∑ k ∈ Finset.range N, p k * weight (lo + k))
      - (∑ k ∈ Finset.range N, p k * h) ≤ 0 := by
    rw [← hsplit]
    exact hmain
  linarith
