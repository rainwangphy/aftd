import AFTD.Prelude
import AFTD.Kb.Physics.CradleAdaptiveRotationRepairs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cradle_parity_interval_discrepancy

Topic: classical_mechanics   Node: 235a62764288

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Write σ as (−1)^h with h=0 or 1. Use sum_filter and reindex the filtered Fin interval by j ↦ j.val/2. Its image is Ico ((i.val+1-h)/2) ((j.val+2-h)/2). Use omega on indices including the empty case, and monotonicity of square root.

If both parity subsequences of a real vector indexed by 0 through n have interval discrepancy at most C times square root of length, the signed sum on either parity in any full interval is bounded by C times the square root of the full length.
-/

lemma cradle_parity_interval_discrepancy_neg_one_pow_eq (m : ℕ) : (-1 : ℝ)^m = (-1 : ℝ)^(m % 2) := by
  conv_lhs => rw [← Nat.div_add_mod m 2]
  rw [pow_add, pow_mul]
  simp

lemma cradle_parity_interval_discrepancy_neg_one_pow_eq_one_iff (m : ℕ) : (-1 : ℝ)^m = 1 ↔ m % 2 = 0 := by
  rw [cradle_parity_interval_discrepancy_neg_one_pow_eq]
  have : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> norm_num

lemma cradle_parity_interval_discrepancy_neg_one_pow_eq_neg_one_iff (m : ℕ) : (-1 : ℝ)^m = -1 ↔ m % 2 = 1 := by
  rw [cradle_parity_interval_discrepancy_neg_one_pow_eq]
  have : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> norm_num

lemma cradle_parity_interval_discrepancy_filter_reindex (n : ℕ) (a : Fin (n+1) → ℝ) (b : ℕ → ℕ → ℝ)
    (eq : ∀ j : Fin (n+1), a j = b (j.val%2) (j.val/2))
    (i j : Fin (n+1)) (h : ℕ) (h_le : h ≤ 1) :
    ∑ l ∈ (Finset.Icc i j).filter (fun l => l.val % 2 = h), a l =
    ∑ k ∈ Finset.Ico ((i.val + 1 - h) / 2) ((j.val + 2 - h) / 2), b h k := by
  let s := (Finset.Icc i j).filter (fun l => l.val % 2 = h)
  let t := Finset.Ico ((i.val + 1 - h) / 2) ((j.val + 2 - h) / 2)
  have ht_lt : ∀ k ∈ t, 2 * k + h < n + 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hj : j.val < n + 1 := j.isLt
    have hk2 := hk.2
    omega
  refine Finset.sum_bij'
    (fun l _ => l.val / 2)
    (fun k hk => ⟨2 * k + h, ht_lt k hk⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_filter, Finset.mem_Icc] at hl
    rw [Finset.mem_Ico]
    have h1 := hl.1.1
    have h2 := hl.1.2
    have h3 := hl.2
    omega
  · intro k hk
    rw [Finset.mem_Ico] at hk
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change i.val ≤ 2 * k + h
      omega
    · change 2 * k + h ≤ j.val
      omega
    · change (2 * k + h) % 2 = h
      omega
  · intro l hl
    rw [Finset.mem_filter] at hl
    ext
    dsimp
    have h3 := hl.2
    omega
  · intro k hk
    dsimp
    omega
  · intro l hl
    rw [Finset.mem_filter] at hl
    have hl_mod := hl.2
    rw [eq l]
    rw [hl_mod]

lemma cradle_parity_interval_discrepancy_bound {n : ℕ} {C : ℝ} (pc : 0 ≤ C)
    (a : Fin (n+1) → ℝ) (b : ℕ → ℕ → ℝ)
    (eq : ∀ j : Fin (n+1), a j = b (j.val%2) (j.val/2))
    (sum : ∀ h : ℕ, h ≤ 1 → ∀ i l : ℕ, i < l → 2*(l-1)+h ≤ n →
      |∑ t ∈ Finset.Ico i l, b h t| ≤ C*Real.sqrt ((l-i:ℕ):ℝ))
    (h : ℕ) (h_le : h ≤ 1) (i j : Fin (n+1)) (hij : i ≤ j) :
    |∑ l ∈ (Finset.Icc i j).filter (fun l => l.val % 2 = h), a l| ≤
      C*Real.sqrt ((j.val:ℝ)+1-i.val) := by
  rw [cradle_parity_interval_discrepancy_filter_reindex n a b eq i j h h_le]
  set i_t := (i.val + 1 - h) / 2
  set l_t := (j.val + 2 - h) / 2
  by_cases h_lt : i_t < l_t
  · have h_bnd_cond : 2 * (l_t - 1) + h ≤ n := by
      have hj : j.val < n + 1 := j.isLt
      have : 0 < l_t := by omega
      omega
    have h_sum_bnd := sum h h_le i_t l_t h_lt h_bnd_cond
    have h_le_nat : l_t - i_t ≤ j.val + 1 - i.val := by
      dsimp [i_t, l_t]
      have hj_val : i.val ≤ j.val := hij
      omega
    have h_cast : ((j.val + 1 - i.val : ℕ) : ℝ) = (j.val : ℝ) + 1 - (i.val : ℝ) := by
      have : i.val ≤ j.val + 1 := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [← h_cast]
    have h_le_real : ((l_t - i_t : ℕ) : ℝ) ≤ ((j.val + 1 - i.val : ℕ) : ℝ) := by
      exact_mod_cast h_le_nat
    have h_sqrt_le := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h_le_real) pc
    exact h_sum_bnd.trans h_sqrt_le
  · have h_empty : Finset.Ico i_t l_t = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    rw [h_empty, Finset.sum_empty, abs_zero]
    exact mul_nonneg pc (Real.sqrt_nonneg _)

theorem cradle_parity_interval_discrepancy {n : ℕ} {C : ℝ} (pc : 0 ≤ C)
    (a : Fin (n+1) → ℝ) (b : ℕ → ℕ → ℝ)
    (eq : ∀ j : Fin (n+1), a j = b (j.val%2) (j.val/2))
    (sum : ∀ h : ℕ, h ≤ 1 → ∀ i l : ℕ, i < l → 2*(l-1)+h ≤ n →
      |∑ t ∈ Finset.Ico i l, b h t| ≤ C*Real.sqrt ((l-i:ℕ):ℝ)) :
    ∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then a l else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-i.val) := by
  intro σ h_sq i j hij
  rcases sq_eq_one_iff.mp h_sq with rfl | rfl
  · have h_sum_filter : ∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val = 1 then a l else 0) =
        ∑ l ∈ (Finset.Icc i j).filter (fun l => l.val % 2 = 0), a l := by
      rw [Finset.sum_congr rfl (fun l _ => if_congr (cradle_parity_interval_discrepancy_neg_one_pow_eq_one_iff l.val) rfl rfl)]
      rw [Finset.sum_filter]
    rw [h_sum_filter]
    exact cradle_parity_interval_discrepancy_bound pc a b eq sum 0 (by omega) i j hij
  · have h_sum_filter : ∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val = -1 then a l else 0) =
        ∑ l ∈ (Finset.Icc i j).filter (fun l => l.val % 2 = 1), a l := by
      rw [Finset.sum_congr rfl (fun l _ => if_congr (cradle_parity_interval_discrepancy_neg_one_pow_eq_neg_one_iff l.val) rfl rfl)]
      rw [Finset.sum_filter]
    rw [h_sum_filter]
    exact cradle_parity_interval_discrepancy_bound pc a b eq sum 1 (by omega) i j hij
