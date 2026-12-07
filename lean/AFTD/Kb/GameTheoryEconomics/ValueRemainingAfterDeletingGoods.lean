import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# value_remaining_after_deleting_goods

Topic: fair_division   Node: 6ffe11ee0a3d

Provenance: formalization of a published result. Source: arXiv:2612.05266 Lemma 2.1 -- Online Fair Division with Maximin Share Information

For every number of goods m and agents n, any nonnegative additive valuation u on Fin m, and any subset D of goods with cardinality strictly less than n, the value of the remaining goods Finset.univ \ D under additive_valuation u is at least (n - |D|) times the n-agent maximin share of u.
-/

/-- Deleting h < n goods leaves value at least (n - h) times the n-agent maximin share. -/
theorem value_remaining_after_deleting_goods {m n : ℕ} (u : Fin m → ℝ) (hu : ∀ g, 0 ≤ u g)
    (D : Finset (Fin m)) (hD : D.card < n) :
    (n - D.card : ℝ) * maximin_share (additive_valuation u) n ≤
      additive_valuation u (Finset.univ \ D) := by
  classical
  have hDle : D.card ≤ n := le_of_lt hD
  have hnn : (0:ℝ) ≤ (n:ℝ) - (D.card:ℝ) := by
    have : (D.card:ℝ) ≤ (n:ℝ) := by exact_mod_cast hDle
    linarith
  have hper : ∀ P : Fin m → Fin n,
      (n - D.card : ℝ) * (⨅ k, additive_valuation u (bundle_of P k)) ≤
        additive_valuation u (Finset.univ \ D) := by
    intro P
    haveI hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    set T : Finset (Fin n) := D.image P with hTdef
    set S : Finset (Fin n) := Finset.univ \ T with hSdef
    have hB : 0 ≤ ⨅ k, additive_valuation u (bundle_of P k) := by
      apply le_ciInf
      intro k
      exact Finset.sum_nonneg (fun g _ => hu g)
    have hScard : S.card = n - T.card := by
      rw [hSdef, Finset.card_sdiff]
      simp
    have hTle : T.card ≤ D.card := by
      rw [hTdef]; exact Finset.card_image_le
    have hcard : (n - D.card : ℕ) ≤ S.card := by omega
    have hBddBelow : BddBelow (Set.range (fun k : Fin n => additive_valuation u (bundle_of P k))) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact Finset.sum_nonneg (fun g _ => hu g)
    have hsum : (S.card : ℝ) * (⨅ k, additive_valuation u (bundle_of P k)) ≤
        ∑ k ∈ S, additive_valuation u (bundle_of P k) := by
      have hconst : ∑ k ∈ S, (⨅ k : Fin n, additive_valuation u (bundle_of P k))
          = (S.card : ℝ) * (⨅ k, additive_valuation u (bundle_of P k)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hconst]
      apply Finset.sum_le_sum
      intro k hk
      exact ciInf_le hBddBelow k
    have hsub : S.biUnion (bundle_of P) ⊆ Finset.univ \ D := by
      intro g hg
      rw [Finset.mem_biUnion] at hg
      obtain ⟨k, hkS, hgk⟩ := hg
      rw [Finset.mem_sdiff] at hkS ⊢
      refine ⟨Finset.mem_univ g, ?_⟩
      intro hgD
      have hPg : P g = k := by simpa [bundle_of] using hgk
      exact hkS.2 (by rw [hTdef]; exact Finset.mem_image.mpr ⟨g, hgD, hPg⟩)
    have hunion : ∑ k ∈ S, additive_valuation u (bundle_of P k) ≤ additive_valuation u (Finset.univ \ D) := by
      have hdisj : (S : Set (Fin n)).PairwiseDisjoint (bundle_of P) := by
        intro a _ b _ hab
        change Disjoint (bundle_of P a) (bundle_of P b)
        rw [Finset.disjoint_left]
        intro g hga hgb
        simp only [bundle_of, Finset.mem_filter, Finset.mem_univ, true_and] at hga hgb
        exact hab (hga.symm.trans hgb)
      have h1 : ∑ k ∈ S, additive_valuation u (bundle_of P k)
          = ∑ g ∈ S.biUnion (bundle_of P), u g := by
        simp only [additive_valuation]
        rw [← Finset.sum_biUnion (f := u) hdisj]
      rw [h1]
      simp only [additive_valuation]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun g _ _ => hu g)
    calc (n - D.card : ℝ) * (⨅ k, additive_valuation u (bundle_of P k))
        = ((n - D.card : ℕ) : ℝ) * (⨅ k, additive_valuation u (bundle_of P k)) := by
            rw [Nat.cast_sub hDle]
        _ ≤ (S.card : ℝ) * (⨅ k, additive_valuation u (bundle_of P k)) := by
            apply mul_le_mul_of_nonneg_right _ hB
            exact_mod_cast hcard
        _ ≤ ∑ k ∈ S, additive_valuation u (bundle_of P k) := hsum
        _ ≤ additive_valuation u (Finset.univ \ D) := hunion
  haveI : Nonempty (Fin m → Fin n) := ⟨fun _ => ⟨0, by omega⟩⟩
  rw [maximin_share]
  rw [Real.mul_iSup_of_nonneg hnn]
  exact ciSup_le hper
