import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveComparisonBalanceIff
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_holder_balance_iff

Topic: fair_division   Node: 3ebe294ad029

Provenance: original. Related work: IN-3724, OP-7. Exact test for the simultaneous ties in efx_additive_column_failure_iff, retaining the comparisons of the other complete assignments. Related to arXiv:2208.08782 §4.1 and the contrasting monotone example of arXiv:2604.18216.

Fix a good g, one complete allocation X_k for each agent k, and any predicate K on complete allocations. There are strictly positive additive values making every X_k EFX with k holding g and making every complete EFX allocation satisfy K and have its g-holder tie some rival one-good deletion exactly under the following condition. Each row i has sets P_i and E_i of ordered bundle pairs. Every singleton paired with the empty bundle belongs to P_i. The convex hull of first-minus-second incidence differences for P_i avoids the linear span of those for E_i. In each X_k, agent k holds g and every own bundle paired with a rival one-good deletion belongs to that row's P_i or E_i. Every complete allocation either has a row in whose P_i a rival deletion is paired with the own bundle, or satisfies K with some rival deletion paired with the holder's bundle in the holder's E set.
-/

theorem efx_holder_balance_iff {n m : ℕ} (g : Fin m)
    (X : Fin n → Fin m → Fin n) (K : (Fin m → Fin n) → Prop) :
    let V := fun (a : Finset (Fin m) × Finset (Fin m)) =>
      (∑ x ∈ a.1, Pi.single x (1 : ℝ)) - ∑ x ∈ a.2, Pi.single x (1 : ℝ)
    (∃ u : Fin n → Fin m → ℝ,
      (∀ i x, 0 < u i x) ∧
      (∀ k, X k g = k ∧ is_efx_goods u (X k)) ∧
      ∀ σ, is_efx_goods u σ → K σ ∧ ∃ j, σ g ≠ j ∧ ∃ x ∈ bundle_of σ j,
        additive_valuation (u (σ g)) ((bundle_of σ j).erase x) =
          additive_valuation (u (σ g)) (bundle_of σ (σ g))) ↔
    (∃ P E : Fin n → Set (Finset (Fin m) × Finset (Fin m)),
      (∀ i x, ({x}, ∅) ∈ P i) ∧
      (∀ i, Disjoint (convexHull ℝ (V '' P i))
        (↑(Submodule.span ℝ (V '' E i)) : Set (Fin m → ℝ))) ∧
      (∀ k, X k g = k ∧ ∀ i j, i ≠ j → ∀ x ∈ bundle_of (X k) j,
        (bundle_of (X k) i, (bundle_of (X k) j).erase x) ∈ P i ∪ E i) ∧
      ∀ σ : Fin m → Fin n,
        (∃ i j, i ≠ j ∧ ∃ x ∈ bundle_of σ j,
          ((bundle_of σ j).erase x, bundle_of σ i) ∈ P i) ∨
        (K σ ∧ ∃ j, σ g ≠ j ∧ ∃ x ∈ bundle_of σ j,
          ((bundle_of σ j).erase x, bundle_of σ (σ g)) ∈ E (σ g))) := by
  classical
  intro V
  constructor
  · rintro ⟨u, hu, hx, ht⟩
    let P := fun i => {a : Finset (Fin m) × Finset (Fin m) |
      additive_valuation (u i) a.2 < additive_valuation (u i) a.1}
    let E := fun i => {a : Finset (Fin m) × Finset (Fin m) |
      additive_valuation (u i) a.1 = additive_valuation (u i) a.2}
    refine ⟨P, E, ?_, ?_, ?_, ?_⟩
    · intro i x
      simpa [P, additive_valuation] using hu i x
    · intro i
      exact (additive_comparison_balance_iff (P i) (E i)).mp
        ⟨u i, fun _ h => h, fun _ h => h⟩
    · intro k
      refine ⟨(hx k).1, ?_⟩
      intro i j hij x h
      rcases ((hx k).2 i j hij x h).lt_or_eq with hl | he
      · exact Or.inl hl
      · exact Or.inr he.symm
    · intro σ
      by_cases he : is_efx_goods u σ
      · exact Or.inr (ht σ he)
      · unfold is_efx_goods at he
        push Not at he
        exact Or.inl he
  · rintro ⟨P, E, hp, hd, hx, ht⟩
    choose u hu he using fun i => (additive_comparison_balance_iff (P i) (E i)).mpr (hd i)
    refine ⟨u, ?_, ?_, ?_⟩
    · intro i x
      simpa [additive_valuation] using hu i _ (hp i x)
    · intro k
      refine ⟨(hx k).1, ?_⟩
      intro i j hij x h
      rcases (hx k).2 i j hij x h with h1 | h2
      · exact (hu i _ h1).le
      · exact (he i _ h2).ge
    · intro σ h
      rcases ht σ with ⟨i, j, hij, x, hmem, hlt⟩ | ⟨hk, j, hj, x, hmem, htie⟩
      · exact ((hu i _ hlt).not_ge (h i j hij x hmem)).elim
      · exact ⟨hk, j, hj, x, hmem, he (σ g) _ htie⟩
