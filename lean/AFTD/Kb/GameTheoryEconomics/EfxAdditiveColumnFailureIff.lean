import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxColumnFailureIff
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxAllocation

/-!
# efx_additive_column_failure_iff

Topic: fair_division   Node: 34c5028f529f

Provenance: helper lemma. Additive specialization of efx_column_failure_iff for efx_additive_exists_of_five_le, IN-3724, OP-7. The hdelete hypothesis at n = 5 is the only input needed from arXiv:2612.45371.

Fix nonnegative additive item values for n agents and m goods and a good g. Suppose deleting any agent together with g leaves a complete EFX allocation of the remaining goods among the remaining agents. Replace the values of g by a vector of n entries, leaving all other values fixed. Some nonnegative replacement admits no complete EFX allocation if and only if at some strictly positive replacement every agent can receive g in some complete EFX allocation and in every complete EFX allocation the holder of g ties a one-good deletion from another agent's bundle.
-/

theorem efx_additive_column_failure_iff {n m : ℕ}
    (u : Fin n → Fin m → ℝ) (g : Fin m) (hu : ∀ i x, 0 ≤ u i x)
    (hdelete : ∀ i, ∃ σ : Fin m → Fin n, bundle_of σ i = {g} ∧
      ∀ j k, j ≠ i → k ≠ i → j ≠ k → ∀ x ∈ bundle_of σ k,
        additive_valuation (u j) ((bundle_of σ k).erase x) ≤
          additive_valuation (u j) (bundle_of σ j)) :
    let U := fun (t : Fin n → ℝ) i x => if x = g then t i else u i x
    (∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ ¬ ∃ σ, is_efx_goods (U t) σ) ↔
    (∃ s : Fin n → ℝ, (∀ i, 0 < s i) ∧
      (∀ i, ∃ σ, is_efx_goods (U s) σ ∧ σ g = i) ∧
      ∀ σ, is_efx_goods (U s) σ → ∃ j, σ g ≠ j ∧ ∃ x ∈ bundle_of σ j,
        additive_valuation (U s (σ g)) ((bundle_of σ j).erase x) =
          additive_valuation (U s (σ g)) (bundle_of σ (σ g))) := by
  classical
  intro U
  let v := fun i (B : Finset (Fin m)) => additive_valuation (u i) (B.erase g)
  have hv : ∀ i, Monotone (v i) := by
    intro i A B h
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase g h)
      (fun x _ _ => hu i x)
  have hd : ∀ i, ∃ σ : Fin m → Fin n, bundle_of σ i = {g} ∧
      ∀ j k, j ≠ i → k ≠ i → j ≠ k → ∀ x ∈ bundle_of σ k,
        v j ((bundle_of σ k).erase x) ≤ v j (bundle_of σ j) := by
    intro i
    obtain ⟨σ, he, h⟩ := hdelete i
    have hg : σ g = i := by
      have : g ∈ bundle_of σ i := by simp [he]
      simpa [bundle_of] using this
    refine ⟨σ, he, ?_⟩
    intro j k hj hk hjk x hx
    have h1 : g ∉ bundle_of σ j := by simp [bundle_of, hg, Ne.symm hj]
    have h2 : g ∉ (bundle_of σ k).erase x := by simp [bundle_of, hg, Ne.symm hk]
    simpa only [v, Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2] using
      h j k hj hk hjk x hx
  have hval : (fun (t : Fin n → ℝ) i (B : Finset (Fin m)) =>
        v i B + if g ∈ B then t i else 0) =
      (fun t i => additive_valuation (U t i)) := by
    funext t i B
    have hsum : additive_valuation (U t i) (B.erase g) = v i B := by
      apply Finset.sum_congr rfl
      intro x hx
      exact if_neg (Finset.mem_erase.mp hx).1
    by_cases hg : g ∈ B
    · simp only [hg, if_true, ← hsum]
      simpa [U, additive_valuation] using Finset.sum_erase_add _ (U t i) hg
    · rw [Finset.erase_eq_of_notMem hg] at hsum
      simpa [hg] using hsum.symm
  have he := efx_column_failure_iff v g hv hd
  rw [hval] at he
  exact he
