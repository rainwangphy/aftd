import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_three_holder_slack

Topic: fair_division   Node: 7320e9c4e4d2

Provenance: helper lemma. OP-7, IN-3744. Three-agent control for efx_nonsingleton_holder_slack and efx_singleton_holder_slack. The underlying existence statement appears in arXiv:2002.05119. The order of disjoint ties comes from efx_column_ordered_ties.

For any three agents with strictly positive additive item values and any specified good g, some complete EFX allocation gives the holder of g strictly more than every one-good deletion from a rival bundle.
-/

theorem efx_three_holder_slack {m : ℕ} (u : Fin 3 → Fin m → ℝ)
    (hu : ∀ i x, 0 < u i x) (g : Fin m) :
    ∃ σ : Fin m → Fin 3, is_efx_goods u σ ∧
      ∀ j, σ g ≠ j → ∀ x ∈ bundle_of σ j,
        additive_valuation (u (σ g)) ((bundle_of σ j).erase x) <
          additive_valuation (u (σ g)) (bundle_of σ (σ g)) := by
  classical
  let w (e : ℝ) (i : Fin 3) (x : Fin m) := u i x - if x = g then e else 0
  let U := {e : ℝ | ∀ i S T, additive_valuation (u i) S < additive_valuation (u i) T →
    additive_valuation (w e i) S < additive_valuation (w e i) T}
  have hop : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun S =>
      isOpen_iInter_of_finite fun T => isOpen_iInter_of_finite fun _ => ?_
    have c (S : Finset (Fin m)) : Continuous fun e => additive_valuation (w e i) S := by
      apply continuous_finsetSum
      intro x _
      by_cases hx : x = g <;> simp only [w, hx, ↓reduceIte] <;> fun_prop
    exact isOpen_lt (c S) (c T)
  have z : (0 : ℝ) ∈ U := by
    intro i S T e
    have a : w 0 i = u i := by funext x; simp [w]
    rwa [a]
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hop _ z
  have e : r / 2 ∈ U := sub (by simp [Metric.mem_ball, abs_of_pos hr, half_lt_self hr])
  have nn (i x) : 0 ≤ w (r / 2) i x := by
    have h := e i ∅ {x} (by simpa [additive_valuation] using hu i x)
    simpa [additive_valuation] using h.le
  obtain ⟨σ,s⟩ := efx_three_agents_additive_exists m _ nn
  refine ⟨σ,fun i j ij x hx => le_of_not_gt (fun h =>
    (s i j ij x hx).not_gt (e i _ _ h)),?_⟩
  intro j hj x hx
  have a : g ∈ bundle_of σ (σ g) := by simp [bundle_of]
  have b : g ∉ (bundle_of σ j).erase x := by simp [bundle_of,hj]
  have t (S : Finset (Fin m)) :
      additive_valuation (w (r/2) (σ g)) S = additive_valuation (u (σ g)) S -
        if g ∈ S then r/2 else 0 := by
    simp [additive_valuation,w,Finset.sum_sub_distrib]
  have h := s (σ g) j hj x hx
  rw [t,t,if_pos a,if_neg b,sub_zero] at h
  exact h.trans_lt (sub_lt_self _ (half_pos hr))
