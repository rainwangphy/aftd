import AFTD.Prelude
import AFTD.Kb.Tcs.IsCliqueAggregator
import AFTD.Kb.Tcs.CliqueAggregationRun

/-!
# clique_aggregation_reciprocal_precision

Topic: algorithms   Node: 9afb9e2bf70c

Provenance: helper lemma. OP-3915, arXiv:2612.27179, Open Question 10 and Definition 1. Justifies reciprocal precision for the real tolerance parameter in Open Question 10.

Fix n, graph G on Fin n, n labelings C, Boolean input and output machine M and any function T from naturals to naturals. For every real 0 < ε < 1 there exists a list L with is_clique_aggregator G ε L and clique_aggregation_run M G C q L (T q), where q=⌈1/ε⌉, if and only if for every natural q ≥ 2 there exists a list L with is_clique_aggregator G (1/q) L and clique_aggregation_run M G C q L (T q).
-/

theorem clique_aggregation_reciprocal_precision {n : ℕ} (G : SimpleGraph (Fin n))
    (C : Fin n → Fin n → Fin n) (M : Turing.TM2ComputableAux Bool Bool) (T : ℕ → ℕ) :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ L, is_clique_aggregator G ε L ∧ clique_aggregation_run M G C ⌈1 / ε⌉₊ L (T ⌈1 / ε⌉₊)) ↔
    (∀ q : ℕ, 2 ≤ q →
      ∃ L, is_clique_aggregator G (1 / (q : ℝ)) L ∧ clique_aggregation_run M G C q L (T q)) := by
  classical
  constructor
  · intro h q hq
    have hr : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
    have h0 : 0 < (q : ℝ) := by linarith
    simpa only [one_div_one_div,Nat.ceil_natCast] using
      h (1 / (q : ℝ)) (by positivity) ((div_lt_iff₀ h0).mpr (by linarith))
  · intro h ε ep eu
    let q := ⌈1 / ε⌉₊
    have hi : 1 / ε ≤ (q : ℝ) := Nat.le_ceil _
    have hq : 2 ≤ q := by
      have a : (1:ℝ) < q := lt_of_lt_of_le ((lt_div_iff₀ ep).mpr (by linarith)) hi
      exact_mod_cast (show (1:ℝ) < q from a)
    have he : 1 / (q : ℝ) ≤ ε := by
      simpa only [one_div_one_div] using one_div_le_one_div_of_le (by positivity) hi
    obtain ⟨L,⟨hd,hc⟩,hr⟩ := h q hq
    refine ⟨L,⟨?_,hc⟩,hr⟩
    intro S hS
    by_cases hs : S = ∅
    · subst S
      simp
    have a : (1:ℝ) ≤ S.card := by exact_mod_cast (Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hs))
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) (Nat.cast_nonneg _)) (sub_nonneg.mpr a)) (hd S hS)
