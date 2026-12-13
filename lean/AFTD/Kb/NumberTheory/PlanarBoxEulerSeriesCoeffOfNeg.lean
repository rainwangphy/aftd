import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarBoxEulerSeriesCoeff
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.PlanarBoxTriangleMergerCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.PlanarBoxEulerTriangles
import AFTD.Kb.NumberTheory.PlanarBoxEulerFactorTriples

/-!
# planar_box_euler_series_coeff_of_neg

Topic: elementary_number_theory   Node: 42c10cfa7497

Provenance: helper lemma. arXiv:2610.16562

For every natural number m >= 2, any negative integer d < 0, and any natural number s, planar_box_euler_series_coeff m d s = 0.
-/

private lemma planar_box_euler_series_coeff_of_neg_term_nonneg {m a b : ℕ} {c : ℕ × ℕ × ℕ}
    (hc : c ∈ planar_box_euler_factor_triples m a b) :
    (0:ℤ) ≤ ((c.1 : ℤ) + (c.2.1 : ℤ) + (c.2.2 : ℤ) - 1) := by
  simp only [planar_box_euler_factor_triples, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range] at hc
  rcases c with ⟨u, v, w⟩
  simp_all only
  linarith

private lemma planar_box_euler_series_coeff_of_neg_merger_count_zero
    (m a b : ℕ) (d : ℤ) (hd : d < 0) (s : ℕ) :
    planar_box_triangle_merger_count m a b d s = 0 := by
  rw [planar_box_triangle_merger_count]
  set T : Finset (ℕ × ℕ × ℕ) := planar_box_euler_factor_triples m a b
  have hempty :
      {k : ℕ × ℕ × ℕ → ℕ |
        (∀ (c : ℕ × ℕ × ℕ), k c ≠ 0 → c ∈ T) ∧
          {c ∈ T | k c ≠ 0}.card + 3 = s ∧
            ∑ c ∈ T, (↑(k c) : ℤ) * ((c.1 : ℤ) + (c.2.1 : ℤ) + (c.2.2 : ℤ) - 1) = d - (a : ℤ) * (b : ℤ)} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hsupp, hcard, hsum⟩
    have hnonneg :
        0 ≤ ∑ c ∈ T, (↑(k c) : ℤ) * ((c.1 : ℤ) + (c.2.1 : ℤ) + (c.2.2 : ℤ) - 1) := by
      apply Finset.sum_nonneg
      intro c hc
      exact mul_nonneg (by exact_mod_cast Nat.zero_le (k c))
        (planar_box_euler_series_coeff_of_neg_term_nonneg hc)
    have hneg : d - (a : ℤ) * (b : ℤ) < 0 := by
      have hab : (0 : ℤ) ≤ (a : ℤ) * (b : ℤ) :=
        mul_nonneg (by exact_mod_cast Nat.zero_le a) (by exact_mod_cast Nat.zero_le b)
      linarith
    linarith
  rw [hempty]
  simp

/-- The Euler product series coefficient vanishes for negative deficit d < 0. -/
theorem planar_box_euler_series_coeff_of_neg (m : ℕ) (hm : 2 ≤ m) (d : ℤ) (hd : d < 0) (s : ℕ) :
    planar_box_euler_series_coeff m d s = 0 := by
  rw [planar_box_euler_series_coeff]
  have hdne : ¬ (d = 2 * (m : ℤ) ∧ s = 3) := by
    rintro ⟨h, -⟩
    have hnon : (0 : ℤ) ≤ 2 * (m : ℤ) := by positivity
    linarith
  rw [if_neg hdne, Nat.zero_add]
  apply Finset.sum_eq_zero
  intro ab hab
  exact planar_box_euler_series_coeff_of_neg_merger_count_zero m ab.1 ab.2 d hd s
