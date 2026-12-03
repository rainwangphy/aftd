import AFTD.Prelude
import AFTD.Kb.Tcs.HittingWeight
import AFTD.Kb.Tcs.HittingWeightEmpty
import AFTD.Kb.Tcs.MinimalHittingSets

/-!
# hitting_weight_adjoin_empty_family_ge

Topic: graphs   Node: 203e3d36122e

Provenance: helper lemma. arXiv:2612.00371, Conjecture 8.3

For any natural number s with 1 ≤ s and any finite set D with D.card ≤ s, letting t : ℝ = (D.card : ℝ) / (s : ℝ), the singleton family {D} satisfies hitting_weight s {D} ≥ (1 - Real.exp (- t)) * hitting_weight s (∅ : Finset (Finset α)).
-/

/-- Adjoining a set to the empty family satisfies the sharp adjunction weight bound. -/
theorem hitting_weight_adjoin_empty_family_ge {α : Type*} [DecidableEq α]
    (s : ℕ) (hs : 1 ≤ s)
    (D : Finset α) (hD : D.card ≤ s) :
    let t : ℝ := (D.card : ℝ) / (s : ℝ)
    hitting_weight s {D} ≥ (1 - Real.exp (- t)) * hitting_weight s (∅ : Finset (Finset α)) := by
  intro t
  have h_min : minimal_hitting_sets {D} = Finset.image (fun x => {x}) D := by
    ext T
    simp [minimal_hitting_sets]
    constructor
    · rintro ⟨hTD, ⟨x, hx⟩, hT_min⟩
      rw [Finset.mem_inter] at hx
      refine ⟨x, hx.2, ?_⟩
      by_contra h_ne
      have h_ssub : {x} ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx.1, h_ne⟩
      have h_empty := hT_min {x} h_ssub
      have h_in : x ∈ {x} ∩ D := Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hx.2⟩
      rw [h_empty] at h_in
      exact Finset.notMem_empty x h_in
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Finset.singleton_subset_iff.mpr hx, ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hx⟩⟩, ?_⟩
      intro S hS
      rw [Finset.ssubset_singleton_iff] at hS
      subst hS
      exact Finset.empty_inter D
  have h_hw : hitting_weight s {D} = t := by
    dsimp [hitting_weight, t]
    rw [h_min, Finset.sum_image]
    · simp only [Finset.card_singleton, Nat.cast_one]
      have h_zpow : (s : ℝ) ^ (- (1 : ℤ)) = (s : ℝ)⁻¹ := zpow_neg_one (s : ℝ)
      simp_rw [h_zpow]
      rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    · intro x _ y _ hxy
      exact Finset.singleton_injective hxy
  rw [h_hw, hitting_weight_empty, mul_one]
  have h_exp := Real.add_one_le_exp (- t)
  linarith
