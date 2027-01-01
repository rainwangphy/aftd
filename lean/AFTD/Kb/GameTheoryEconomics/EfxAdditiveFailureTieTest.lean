import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxColumnOrderedTies
import AFTD.Kb.GameTheoryEconomics.EfxAdditiveColumnFailureIff
import AFTD.Kb.GameTheoryEconomics.EfxIntegerIndependentPerturbation
import AFTD.Kb.GameTheoryEconomics.EfxExistsOfStrictlyPositiveProfiles
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_additive_failure_tie_test

Topic: fair_division   Node: 55b96417ba1f

Provenance: original. Related work: OP-7, IN-3724. A local criterion for arXiv:2208.08782 §4.1 Open Problem 2 in terms of n disjoint-bundle comparisons, extending efx_column_failure_iff. The assumption at n = 5 is the external four-agent theorem of arXiv:2612.45371. Compare the continuous existence criterion in arXiv:2510.04915.

Fix n agents, m goods and a good g. Assume for every strictly positive additive table and each agent i that removing i and g leaves a complete EFX allocation of the remaining goods among the other agents. A nonnegative additive table without complete EFX exists at these dimensions if and only if there is a strictly positive table v with the following properties. Each row has no nonzero integer relation on goods other than g. For each i there are disjoint bundles A_i and B_i of equal value to i with g in A_i. Each i receives g in some complete EFX allocation at v. For every real additive table w preserving all strict bundle comparisons of every row of v, a complete EFX allocation exists at w exactly when some i values A_i at least as much as B_i at w.
-/

theorem efx_additive_failure_tie_test {n m : ℕ} (g : Fin m)
    (hdelete : ∀ u : Fin n → Fin m → ℝ, (∀ i x, 0 < u i x) →
      ∀ i, ∃ σ : Fin m → Fin n, bundle_of σ i = {g} ∧
        ∀ j k, j ≠ i → k ≠ i → j ≠ k → ∀ x ∈ bundle_of σ k,
          additive_valuation (u j) ((bundle_of σ k).erase x) ≤
            additive_valuation (u j) (bundle_of σ j)) :
    (∃ u : Fin n → Fin m → ℝ, (∀ i x, 0 ≤ u i x) ∧ ¬ ∃ σ, is_efx_goods u σ) ↔
    (∃ (v : Fin n → Fin m → ℝ) (A B : Fin n → Finset (Fin m)),
      (∀ i x, 0 < v i x) ∧
      (∀ i (z : Fin m → ℤ), z g = 0 → (∑ x, (z x : ℝ) * v i x) = 0 → z = 0) ∧
      (∀ i, g ∈ A i ∧ Disjoint (A i) (B i) ∧
        additive_valuation (v i) (A i) = additive_valuation (v i) (B i)) ∧
      (∀ i, ∃ σ, is_efx_goods v σ ∧ σ g = i) ∧
      ∀ w : Fin n → Fin m → ℝ,
        (∀ i S T, additive_valuation (v i) S < additive_valuation (v i) T →
          additive_valuation (w i) S < additive_valuation (w i) T) →
        ((∃ σ, is_efx_goods w σ) ↔
          ∃ i, additive_valuation (w i) (B i) ≤ additive_valuation (w i) (A i))) := by
  classical
  constructor
  · rintro ⟨u, hu, hbad⟩
    have hpos : ∃ p : Fin n → Fin m → ℝ, (∀ i x, 0 < p i x) ∧
        ¬ ∃ σ, is_efx_goods p σ := by
      by_contra h
      push Not at h
      exact hbad (efx_exists_of_strictly_positive_profiles m n h u hu)
    obtain ⟨p, hp, hf⟩ := hpos
    obtain ⟨a, ha, hind, -, href⟩ := efx_integer_independent_perturbation p hp 1 one_pos
    have ha' : ∀ i x, 0 < a i x := fun i x => (ha i x).1
    have col := efx_additive_column_failure_iff a g (fun i x => (ha' i x).le)
      (hdelete a ha')
    obtain ⟨s, hs, hall, hties⟩ := col.mp ⟨fun i => a i g, fun i => (ha' i g).le, by
      rintro ⟨σ, hσ⟩
      have he : (fun i x => if x = g then a i g else a i x) = a := by
        funext i x
        by_cases h : x = g <;> simp [h]
      change is_efx_goods (fun i x => if x = g then a i g else a i x) σ at hσ
      rw [he] at hσ
      exact hf ⟨σ, href σ hσ⟩⟩
    let v := fun i x => if x = g then s i else a i x
    have hv : ∀ i x, 0 < v i x := fun i x => by
      unfold v
      split
      · exact hs i
      · exact ha' i x
    have hi : ∀ i (z : Fin m → ℤ), z g = 0 →
        (∑ x, (z x : ℝ) * v i x) = 0 → z = 0 := by
      intro i z hz h
      apply hind i
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro x _
      by_cases he : x = g <;> simp [v, he, hz]
    obtain ⟨A, B, hab, -, -, hw⟩ := efx_column_ordered_ties v g hi hall hties
    exact ⟨v, A, B, hv, hi, hab, hall, hw⟩
  · rintro ⟨v, A, B, hv, -, hab, -, hw⟩
    let w (e : ℝ) := fun i x => v i x - if x = g then e else 0
    let U := {e : ℝ | ∀ i S T, additive_valuation (v i) S < additive_valuation (v i) T →
      additive_valuation (w e i) S < additive_valuation (w e i) T}
    have hop : IsOpen U := by
      simp only [U, Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun S =>
        isOpen_iInter_of_finite fun T => isOpen_iInter_of_finite fun _ => ?_
      have hcont (R : Finset (Fin m)) : Continuous fun e => additive_valuation (w e i) R := by
        apply continuous_finsetSum
        intro x _
        by_cases hx : x = g <;> simp only [w, hx, ↓reduceIte] <;> fun_prop
      exact isOpen_lt (hcont S) (hcont T)
    have h0 : (0 : ℝ) ∈ U := by
      have h : w 0 = v := by funext i x; simp [w]
      intro i S T h'
      rwa [h]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hop _ h0
    have hfit : r / 2 ∈ U :=
      hball (by simp [Metric.mem_ball, abs_of_pos hr, half_lt_self hr])
    have hnonneg (i x) : 0 ≤ w (r / 2) i x := by
      have h := hfit i ∅ {x} (by simpa [additive_valuation] using hv i x)
      simpa [additive_valuation] using h.le
    refine ⟨w (r / 2), hnonneg, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := (hw _ hfit).mp h
    obtain ⟨ha, hd, he⟩ := hab i
    have hb := Finset.disjoint_left.mp hd ha
    have hdiff (S : Finset (Fin m)) :
        additive_valuation (w (r / 2) i) S = additive_valuation (v i) S -
          if g ∈ S then r / 2 else 0 := by
      simp [additive_valuation, w, Finset.sum_sub_distrib]
    rw [hdiff, hdiff, if_pos ha, if_neg hb, he, sub_zero] at hi
    exact (sub_lt_self _ (half_pos hr)).not_ge hi
