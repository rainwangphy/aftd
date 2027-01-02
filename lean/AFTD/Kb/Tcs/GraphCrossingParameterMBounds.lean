import AFTD.Prelude

/-!
# graph_crossing_parameter_m_bounds

Topic: graphs   Node: 35011718737d

Provenance: helper lemma. arXiv:2612.44632 Theorem 3 (a) -- The k-page crossing number of the complete graph

For all positive integers n and k, and every simple graph G on n vertices with decidable adjacency, if (k + 1)n ≤ G.edgeFinset.card, then the real number x = 2 * G.edgeFinset.card / ((k + 1) * n) satisfies 2 ≤ x, 1 ≤ ⌊x⌋.toNat, and ⌊x⌋.toNat ≤ (n - 1) / 2.
-/

/-- Bounds on the optimal parameter x = 2e / ((k + 1)n) and m = ⌊x⌋.toNat for graphs with at least (k + 1)n edges. -/
theorem graph_crossing_parameter_m_bounds {n k : ℕ} (hk : 0 < k) (hn : 0 < n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (he : (k + 1) * n ≤ G.edgeFinset.card) :
    let x : ℝ := 2 * (G.edgeFinset.card : ℝ) / ((k + 1 : ℝ) * (n : ℝ))
    2 ≤ x ∧ 1 ≤ ⌊x⌋.toNat ∧ ⌊x⌋.toNat ≤ (n - 1) / 2 := by
  intro x
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_ge : 2 ≤ (k + 1 : ℝ) := by
    have : 1 ≤ k := hk
    exact_mod_cast Nat.succ_le_succ this
  have hk_pos : 0 < (k + 1 : ℝ) := by linarith
  have hden_pos : 0 < (k + 1 : ℝ) * (n : ℝ) := mul_pos hk_pos hn_pos

  have hx_ge_two : 2 ≤ x := by
    dsimp [x]
    rw [le_div_iff₀ hden_pos]
    have he_real : (((k + 1) * n : ℕ) : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
      exact_mod_cast he
    push_cast at he_real
    linarith

  have h_floor_one : 1 ≤ ⌊x⌋.toNat := by
    have : (2 : ℤ) ≤ ⌊x⌋ := by
      rw [Int.le_floor]
      exact hx_ge_two
    omega

  have h_card_le : (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) / 2 := by
    have h1 : G.edgeFinset.card ≤ n * (n - 1) / 2 := by
      have h := G.card_edgeFinset_le_card_choose_two
      simp only [Fintype.card_fin] at h
      rw [Nat.choose_two_right] at h
      exact h
    have h2 : (G.edgeFinset.card : ℝ) ≤ (n * (n - 1) / 2 : ℕ) := Nat.cast_le.mpr h1
    have h3 : ((n * (n - 1) / 2 : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) / 2 := Nat.cast_div_le
    push_cast at h3
    linarith

  have hx_le : x ≤ ((n - 1 : ℕ) : ℝ) / 2 := by
    dsimp [x]
    rw [div_le_iff₀ hden_pos]
    have h_bound : 2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by linarith
    have h_prod : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (((n - 1 : ℕ) : ℝ) / 2) * ((k + 1 : ℝ) * (n : ℝ)) := by
      have h_diff : (((n - 1 : ℕ) : ℝ) / 2) * ((k + 1 : ℝ) * (n : ℝ)) - (n : ℝ) * ((n - 1 : ℕ) : ℝ) =
          ((n - 1 : ℕ) : ℝ) * (n : ℝ) * ((k + 1 : ℝ) - 2) / 2 := by ring
      have h_nonneg : 0 ≤ ((n - 1 : ℕ) : ℝ) * (n : ℝ) * ((k + 1 : ℝ) - 2) / 2 := by
        apply div_nonneg
        · apply mul_nonneg
          · exact mul_nonneg (Nat.cast_nonneg (n - 1)) (le_of_lt hn_pos)
          · linarith
        · linarith
      linarith
    linarith

  have h_floor_le : ⌊x⌋.toNat ≤ (n - 1) / 2 := by
    have h1 : ⌊x⌋ ≤ ⌊((n - 1 : ℕ) : ℝ) / 2⌋ := Int.floor_mono hx_le
    have h2 : ⌊((n - 1 : ℕ) : ℝ) / (2 : ℝ)⌋ = (((n - 1) / 2 : ℕ) : ℤ) := by
      have h := Int.floor_div_natCast ((n - 1 : ℕ) : ℝ) 2
      push_cast at h
      rw [h]
      simp
    rw [h2] at h1
    omega

  exact ⟨hx_ge_two, h_floor_one, h_floor_le⟩
