import AFTD.Prelude

/-!
# min_lym_weight_submultiplicative_imp_convergent

Topic: combinatorics   Node: c46b60cce3de

Provenance: formalization of a published result. Source: arXiv:2612.22488 Section 6, Problem 2

If a positive real sequence L is submultiplicative in the sense that L(n+m) ≤ L(n) * L(m) for all n, m ≥ 1, then the sequence (L(n)^{1/n})_{n ≥ 1} converges as n tends to infinity by Fekete's lemma.
-/

open Filter Topology in
lemma min_lym_weight_submultiplicative_imp_convergent_subadditive_log_L
    (L : ℕ → ℝ)
    (h_pos : ∀ n : ℕ, 1 ≤ n → 0 < L n)
    (h_sub : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → L (n + m) ≤ L n * L m) :
    Subadditive (fun n => if n = 0 then 0 else Real.log (L n)) := by
  intro m n
  by_cases hm : m = 0
  · subst hm
    simp
  by_cases hn : n = 0
  · subst hn
    simp
  have hmn : m + n ≠ 0 := by omega
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hmn1 : 1 ≤ m + n := by omega
  simp only [hm, hn, hmn, ↓reduceIte]
  have hLmn_le := h_sub m n hm1 hn1
  have hLm_pos := h_pos m hm1
  have hLn_pos := h_pos n hn1
  have hLmn_pos := h_pos (m + n) hmn1
  rw [← Real.log_mul hLm_pos.ne' hLn_pos.ne']
  exact Real.log_le_log hLmn_pos hLmn_le

open Filter Topology in
lemma min_lym_weight_submultiplicative_imp_convergent_tendsto_atBot_of_not_bddBelow
    {u : ℕ → ℝ} (h : Subadditive u) (hu0 : u 0 = 0)
    (hnot : ¬ BddBelow (Set.range (fun n => u n / (n : ℝ)))) :
    Tendsto (fun n => u n / (n : ℝ)) atTop atBot := by
  rw [tendsto_atBot]
  intro B
  obtain ⟨_, ⟨n, rfl⟩, hn_lt⟩ : ∃ x ∈ Set.range (fun n => u n / (n : ℝ)), x < min B (-1) := by
    by_contra! hle
    exact hnot ⟨min B (-1), by
      rintro _ ⟨n, rfl⟩
      exact hle _ ⟨n, rfl⟩⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, div_zero, hu0] at hn_lt
    have : (0 : ℝ) < -1 := hn_lt.trans_le (min_le_right B (-1))
    linarith
  have h_ev := h.eventually_div_lt_of_div_lt hn0 hn_lt
  filter_upwards [h_ev] with p hp
  exact hp.le.trans (min_le_left B (-1))

open Filter Topology in
/-- Fekete's submultiplicative convergence criterion: submultiplicativity of a positive sequence implies convergence of its n-th roots. -/
theorem min_lym_weight_submultiplicative_imp_convergent
    (L : ℕ → ℝ)
    (h_pos : ∀ n : ℕ, 1 ≤ n → 0 < L n)
    (h_sub : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → L (n + m) ≤ L n * L m) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (L n) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 c) := by
  let u : ℕ → ℝ := fun n => if n = 0 then 0 else Real.log (L n)
  have hu_sub : Subadditive u :=
    min_lym_weight_submultiplicative_imp_convergent_subadditive_log_L L h_pos h_sub
  have hu0 : u 0 = 0 := rfl
  have h_eq : (fun n => Real.exp (u n / (n : ℝ))) =ᶠ[atTop]
      (fun n => (L n) ^ ((1 : ℝ) / (n : ℝ))) := by
    have h_ev : ∀ᶠ (n : ℕ) in atTop, 1 ≤ n := eventually_ge_atTop 1
    filter_upwards [h_ev] with n hn
    have hn0 : n ≠ 0 := by omega
    have hu : u n = Real.log (L n) := by
      dsimp [u]
      simp [hn0]
    rw [hu]
    have hLn : 0 < L n := h_pos n hn
    rw [Real.rpow_def_of_pos hLn]
    congr 1
    ring
  by_cases hbdd : BddBelow (Set.range (fun n => u n / (n : ℝ)))
  · refine ⟨Real.exp hu_sub.lim, ?_⟩
    have h1 := hu_sub.tendsto_lim hbdd
    have h2 := (Real.continuous_exp.tendsto hu_sub.lim).comp h1
    exact Tendsto.congr' h_eq h2
  · refine ⟨0, ?_⟩
    have h1 := min_lym_weight_submultiplicative_imp_convergent_tendsto_atBot_of_not_bddBelow hu_sub hu0 hbdd
    have h2 := Real.tendsto_exp_atBot.comp h1
    exact Tendsto.congr' h_eq h2
