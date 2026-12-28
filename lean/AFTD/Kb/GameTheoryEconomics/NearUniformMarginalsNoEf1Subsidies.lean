import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubmodularNoEf1EnvyFreeableAllPopulations
import AFTD.Kb.GameTheoryEconomics.AllocationIsEf1
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# near_uniform_marginals_no_ef1_subsidies

Topic: fair_division   Node: c229a6ab50ae

Provenance: original. Related work: OP-4563. Real-valued contrast to unit steps, using submodular_no_ef1_envy_freeable_all_populations and arXiv:2610.14994 Theorem 5.1. Related experiments 85239 and 85268.

For every n at least three and every real ε strictly between zero and one there are n normalized monotone nonnegative submodular valuations on n+1 goods with every marginal gain positive and in [1−ε,1), for which no complete allocation is both EF1 and envy-freeable.
-/

open Finset

set_option maxHeartbeats 1200000

theorem near_uniform_marginals_no_ef1_subsidies (n : ℕ) (hn : 3 ≤ n)
    (ε : ℝ) (he : 0 < ε) (he1 : ε < 1) :
    ∃ v : Fin n → Finset (Fin (n+1)) → ℝ,
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) ∧
      (∀ i S T, v i (S ∪ T) + v i (S ∩ T) ≤ v i S + v i T) ∧
      (∀ i S g, g ∉ S →
        0 < v i (insert g S) - v i S ∧
        1 - ε ≤ v i (insert g S) - v i S ∧ v i (insert g S) - v i S < 1) ∧
      ∀ A, ¬ (allocation_is_ef1 v A ∧ allocation_is_envy_freeable v A) := by
  classical
  obtain ⟨v, hv, submod, no⟩ := submodular_no_ef1_envy_freeable_all_populations n hn
  obtain ⟨a, _, best⟩ := exists_max_image univ (fun i => v i univ)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  let M := v a univ
  have nn (i S) : 0 ≤ v i S := (hv i).2.1.trans ((hv i).2.2 _ S (empty_subset _))
  have upper (i S) : v i S ≤ M :=
    ((hv i).2.2 S univ (subset_univ _)).trans (best i (mem_univ _))
  have den : 0 < 1 + M := add_pos_of_pos_of_nonneg zero_lt_one (nn a univ)
  let α := ε / (1 + M)
  have ap : 0 < α := div_pos he den
  have scale : α * (1 + M) = ε := div_mul_cancel₀ _ den.ne'
  have base : 0 < 1 - ε := sub_pos.mpr he1
  let w := fun i (S : Finset (Fin (n+1))) => (1 - ε) * (S.card : ℝ) + α * v i S
  have empty (i) : w i ∅ = 0 := by simp [w, (hv i).1]
  have pos (i) (S : Finset (Fin (n+1))) (hs : 0 < S.card) : 0 < w i S := by
    have card : 0 < (S.card : ℝ) := by exact_mod_cast hs
    exact add_pos_of_pos_of_nonneg (mul_pos base card) (mul_nonneg ap.le (nn i S))
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨empty i, (empty i).ge, ?_⟩
    intro S T h
    have card : (S.card : ℝ) ≤ T.card := by exact_mod_cast card_le_card h
    exact add_le_add (mul_le_mul_of_nonneg_left card base.le)
      (mul_le_mul_of_nonneg_left ((hv i).2.2 S T h) ap.le)
  · intro i S T
    have card : ((S ∪ T).card : ℝ) + (S ∩ T).card = (S.card : ℝ) + T.card := by
      exact_mod_cast card_union_add_card_inter S T
    have idn := congrArg (fun x : ℝ => (1 - ε) * x) card
    have sub := mul_le_mul_of_nonneg_left (submod i S T) ap.le
    unfold w
    linarith only [idn, sub]
  · intro i S g hg
    have lo := mul_nonneg ap.le
      (sub_nonneg.mpr ((hv i).2.2 S (insert g S) (subset_insert g S)))
    have hi : α * (v i (insert g S) - v i S) < α * (1 + M) :=
      mul_lt_mul_of_pos_left (by linarith only [upper i (insert g S), nn i S]) ap
    rw [scale] at hi
    unfold w
    rw [card_insert_of_notMem hg, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [lo, hi, base]
  · rintro A ⟨ef, p, hp, paid⟩
    apply no A
    constructor
    · -- The count in EfcClone.sizes uses only positivity on nonempty bundles.
      have total : (∑ j, (allocation_bundle A j).card) = n + 1 := by
        have h : (univ : Finset (Fin (n+1))).card = ∑ j, (allocation_bundle A j).card :=
          card_eq_sum_card_fiberwise (f := A) (fun _ _ => mem_univ _)
        simpa only [card_univ, Fintype.card_fin] using h.symm
      have big : ∃ j, 1 < (allocation_bundle A j).card := by
        by_contra! h
        have b : (∑ j, (allocation_bundle A j).card) ≤ ∑ _ : Fin n, (1 : ℕ) :=
          sum_le_sum fun j _ => h j
        simp only [total, sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_fin] at b
        omega
      obtain ⟨d, hd⟩ := big
      have dense (j) : 1 ≤ (allocation_bundle A j).card := by
        by_contra! bad
        have e := card_eq_zero.mp (show (allocation_bundle A j).card = 0 by omega)
        rcases ef j d with h | ⟨g, hg, h⟩
        · rw [e, empty] at h
          exact (pos j (allocation_bundle A d) (by omega)).not_ge h
        rw [e, empty] at h
        exact (pos j ((allocation_bundle A d).erase g) (by
          rw [card_erase_of_mem hg]
          omega)).not_ge h
      let R := (univ : Finset (Fin n)).erase d
      have count : (∑ _ ∈ R, (1 : ℕ)) = n - 1 := by
        simp only [sum_const, smul_eq_mul, mul_one, R, card_erase_of_mem (mem_univ d),
          card_univ, Fintype.card_fin]
      have eq : (∑ j ∈ R, (allocation_bundle A j).card) + (allocation_bundle A d).card =
          n + 1 := (sum_erase_add univ (fun j => (allocation_bundle A j).card)
            (mem_univ d)).trans total
      have single (j) (hj : j ≠ d) : (allocation_bundle A j).card = 1 := by
        by_contra bad
        have strict : (∑ _ ∈ R, (1 : ℕ)) < ∑ i ∈ R, (allocation_bundle A i).card :=
          sum_lt_sum (fun i _ => dense i)
            ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, lt_of_le_of_ne (dense j) (Ne.symm bad)⟩
        omega
      -- Against the large bundle the owner of a singleton has no advantage
      -- from the cardinality term, even after deleting one good.
      have recover (i) (S T : Finset (Fin (n+1))) (st : S.card ≤ T.card)
          (h : w i T ≤ w i S) : v i T ≤ v i S := by
        have card : (S.card : ℝ) ≤ T.card := by exact_mod_cast st
        unfold w at h
        apply (mul_le_mul_iff_right₀ ap).mp
        linarith only [h, mul_le_mul_of_nonneg_left card base.le]
      intro i j
      by_cases hj : j = d
      · subst j
        by_cases hi : i = d
        · subst i
          exact Or.inl le_rfl
        rcases ef i d with h | ⟨g, hg, h⟩
        · refine Or.inl (recover i (allocation_bundle A i) (allocation_bundle A d) ?_ h)
          rw [single i hi]
          exact hd.le
        refine Or.inr ⟨g, hg, recover i (allocation_bundle A i)
          ((allocation_bundle A d).erase g) ?_ h⟩
        rw [single i hi, card_erase_of_mem hg]
        omega
      obtain ⟨g, hg⟩ := card_eq_one.mp (single j hj)
      refine Or.inr ⟨g, by simp [hg], ?_⟩
      simpa [hg] using (hv i).2.2 ∅ (allocation_bundle A i) (empty_subset _)
    · -- Absorb the common cardinality term into the nonnegative payments.
      let q := fun j => ((1 - ε) * ((allocation_bundle A j).card : ℝ) + p j) / α
      have qnn (j) : 0 ≤ q j := by
        unfold q
        exact div_nonneg (add_nonneg (mul_nonneg base.le (Nat.cast_nonneg _)) (hp j)) ap.le
      refine ⟨q, qnn, ?_⟩
      intro i j
      have h := paid i j
      unfold w at h
      apply (mul_le_mul_iff_right₀ ap).mp
      simp only [q, mul_add, mul_div_cancel₀ _ ap.ne']
      linarith only [h]
