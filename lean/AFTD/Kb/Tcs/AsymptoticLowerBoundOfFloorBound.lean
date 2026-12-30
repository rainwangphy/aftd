import AFTD.Prelude

/-!
# asymptotic_lower_bound_of_floor_bound

Topic: online_algorithms   Node: 1d52ccc93d78

Provenance: helper lemma. arXiv:2612.41520 Section 1

If a real ratio ρ and additive constant β satisfy ⌊(8ω + 1) / 5⌋ ≤ ρω + β for all positive integers ω ≥ 1, then ρ ≥ 8/5.
-/

/-- If ⌊(8ω + 1)/5⌋ ≤ ρω + β for all ω ≥ 1, then ρ ≥ 8/5. -/
theorem asymptotic_lower_bound_of_floor_bound (ρ β : ℝ)
    (h : ∀ ω : ℕ, 1 ≤ ω → (⌊((8 : ℝ) * ω + 1) / 5⌋ : ℝ) ≤ ρ * (ω : ℝ) + β) :
    8 / 5 ≤ ρ := by
  by_contra hlt
  have hlt : ρ < 8 / 5 := not_le.mp hlt
  have hdiff : 0 < 8 / 5 - ρ := sub_pos.mpr hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((β + 1) / (8 / 5 - ρ))
  have h1 : β + 1 < (8 / 5 - ρ) * (n : ℝ) := (div_lt_iff₀' hdiff).mp hn
  have h2 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h3 : (8 / 5 - ρ) * (n : ℝ) ≤ (8 / 5 - ρ) * ((n + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (le_of_lt hdiff)
  have h4 : β + 1 < (8 / 5 - ρ) * ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le h1 h3
  have h_floor : ((8 : ℝ) * (n + 1 : ℕ) + 1) / 5 - 1 < (⌊((8 : ℝ) * (n + 1 : ℕ) + 1) / 5⌋ : ℝ) :=
    Int.sub_one_lt_floor _
  have h_bound : (⌊((8 : ℝ) * (n + 1 : ℕ) + 1) / 5⌋ : ℝ) ≤ ρ * ((n + 1 : ℕ) : ℝ) + β :=
    h (n + 1) (by omega)
  have h_comb : ((8 : ℝ) * (n + 1 : ℕ) + 1) / 5 - 1 < ρ * ((n + 1 : ℕ) : ℝ) + β :=
    lt_of_lt_of_le h_floor h_bound
  have h_ring : (8 / 5 - ρ) * ((n + 1 : ℕ) : ℝ) =
      ((8 : ℝ) * (n + 1 : ℕ) + 1) / 5 - 1 - (ρ * ((n + 1 : ℕ) : ℝ) + β) + (β + 4 / 5) := by
    ring
  linarith
