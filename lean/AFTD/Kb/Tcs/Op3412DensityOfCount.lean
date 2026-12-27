import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTransitiveDensity
import AFTD.Kb.Tcs.AlternatingTransitiveCount

/-!
# op3412_density_of_count

Topic: combinatorics   Node: ed60d0b05001

Provenance: helper lemma. Auxiliary result for OP-3412, arXiv:2612.14000, Question 9.2(b).

For every positive m and positive error, uniformly for all sufficiently large n, the upper bound n^m on 2^(m−1) times m factorial times the alternating transitive count implies density at most 2^(1−m) plus the error.
-/

theorem op3412_density_of_count (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (T : Digraph (Fin n)) (c : Fin n → Bool),
      2^(m-1) * m.factorial * alternating_transitive_count T c m ≤ n^m →
      alternating_transitive_density T c m ≤ (2 : ℝ) ^ (1 - (m : ℤ)) + ε := by
  rw [show 1 - (m : ℤ) = -((m - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
  have hnon : ∀ᶠ n : ℕ in Filter.atTop, (n.choose m : ℝ) ≠ 0 := by
    refine Filter.eventually_atTop.mpr ⟨m, fun n hn => ?_⟩
    exact_mod_cast (Nat.choose_pos hn).ne'
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hnon).mp (isEquivalent_choose m).symm
  have ht' := ht.const_mul ((2 : ℝ) ^ (m-1))⁻¹
  rw [mul_one] at ht'
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht'.eventually (gt_mem_nhds (lt_add_of_pos_right _ he)))
  refine ⟨N, fun n hn T c h => ?_⟩
  have hcast : (2 : ℝ)^(m-1) * m.factorial * alternating_transitive_count T c m ≤ (n : ℝ)^m := by
    exact_mod_cast h
  have hbound : (alternating_transitive_count T c m : ℝ) ≤
      ((2 : ℝ)^(m-1))⁻¹ * ((n : ℝ)^m / m.factorial) := by
    have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
    rw [← mul_div_assoc, le_div_iff₀ hf, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hcast
  rw [alternating_transitive_density, Fintype.card_fin]
  refine (div_le_div_of_nonneg_right hbound (Nat.cast_nonneg _)).trans ?_
  rw [mul_div_assoc]
  exact (hN n hn).le
