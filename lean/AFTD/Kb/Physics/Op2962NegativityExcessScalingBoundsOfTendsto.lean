import AFTD.Prelude

/-!
# op_2962_negativity_excess_scaling_bounds_of_tendsto

Topic: quantum_mechanics   Node: dc411e633f54

Provenance: helper lemma. folklore

For any sequence M : ℕ → ℝ and constant L > 0, if m^(3/2) * (M m - 1/2) converges to L as m → ∞, then there exist constants 0 < A < B such that for all sufficiently large m, A * m^(-3/2) ≤ M m - 1/2 and M m - 1/2 ≤ B * m^(-3/2).
-/

open Topology in
/-- Asymptotic convergence of scaled excess negativity implies order-of-magnitude scaling bounds. -/
theorem op_2962_negativity_excess_scaling_bounds_of_tendsto (M : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (h_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (3 / 2 : ℝ) * (M m - 1 / 2)) Filter.atTop (nhds L)) :
    ∃ A B : ℝ, 0 < A ∧ A < B ∧ ∃ K : ℕ, ∀ m ≥ K,
      A * (m : ℝ) ^ (- (3 / 2 : ℝ)) ≤ M m - 1 / 2 ∧ M m - 1 / 2 ≤ B * (m : ℝ) ^ (- (3 / 2 : ℝ)) := by
  refine ⟨L / 2, 2 * L, by linarith, by linarith, ?_⟩
  have h_lower : ∀ᶠ m : ℕ in Filter.atTop,
      L / 2 < (m : ℝ) ^ (3 / 2 : ℝ) * (M m - 1 / 2) :=
    (tendsto_order.mp h_lim).1 (L / 2) (by linarith)
  have h_upper : ∀ᶠ m : ℕ in Filter.atTop,
      (m : ℝ) ^ (3 / 2 : ℝ) * (M m - 1 / 2) < 2 * L :=
    (tendsto_order.mp h_lim).2 (2 * L) (by linarith)
  have h_large : ∀ᶠ m : ℕ in Filter.atTop, (1 : ℕ) ≤ m :=
    Filter.eventually_atTop.2 ⟨1, fun b hb => hb⟩
  have h_all : ∀ᶠ m : ℕ in Filter.atTop,
      (1 : ℕ) ≤ m ∧ (L / 2 < (m : ℝ) ^ (3 / 2 : ℝ) * (M m - 1 / 2) ∧
        (m : ℝ) ^ (3 / 2 : ℝ) * (M m - 1 / 2) < 2 * L) :=
    h_large.and (h_lower.and h_upper)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp h_all
  refine ⟨K, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := (hK m hm).1
  have hlo : L / 2 < (m : ℝ) ^ (3 / 2 : ℝ) * (M m - 1 / 2) := (hK m hm).2.1
  have hhi : (m : ℝ) ^ (3 / 2 : ℝ) * (M m - 1 / 2) < 2 * L := (hK m hm).2.2
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hq : (0 : ℝ) < (m : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hmpos _
  have hp : (m : ℝ) ^ (- (3 / 2 : ℝ)) = ((m : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg (by positivity) (3 / 2 : ℝ)
  constructor
  · rw [hp]
    rw [div_eq_mul_inv]
    have hle1 : (L / 2) / ((m : ℝ) ^ (3 / 2 : ℝ)) ≤ M m - 1 / 2 := by
      rw [div_le_iff₀ hq]
      nlinarith
    simpa [div_eq_mul_inv] using hle1
  · rw [hp]
    have hle2 : M m - 1 / 2 ≤ (2 * L) / ((m : ℝ) ^ (3 / 2 : ℝ)) := by
      rw [le_div_iff₀ hq]
      nlinarith
    simpa [div_eq_mul_inv] using hle2
