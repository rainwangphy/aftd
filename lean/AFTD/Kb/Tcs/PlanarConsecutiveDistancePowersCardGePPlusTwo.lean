import AFTD.Prelude
import AFTD.Kb.Tcs.ConstantDistancePotentialPlanarRigidity

/-!
# planar_consecutive_distance_powers_card_ge_p_plus_two

Topic: combinatorics   Node: a5b5f77b9688

Provenance: helper lemma. knowledgebase node constant_distance_potential_planar_rigidity

For every natural number p ≥ 4 and every finite set A of points in Euclidean 2-space such that every a ∈ A satisfies a ≠ 0, there exist a₁, a₂ ∈ A with ‖a₁‖ ≠ ‖a₂‖, and there exists a real constant C₁ such that ∑_{a ∈ A} ‖u - a‖^(2p) = C₁ for all unit vectors ‖u‖ = 1, the cardinality of A is at least p + 2 (p + 2 ≤ |A|).
-/

/-- Any planar configuration with at least two distinct norms and constant 2p-th distance potential has at least p + 2 sites, as equality at p + 1 forces a single circle. -/
theorem planar_consecutive_distance_powers_card_ge_p_plus_two (p : ℕ) (hp : 4 ≤ p)
    (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (hA0 : ∀ a ∈ A, a ≠ 0)
    (hdiff : ∃ a₁ ∈ A, ∃ a₂ ∈ A, ‖a₁‖ ≠ ‖a₂‖)
    (hC₁ : ∃ C₁ : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      (∑ a ∈ A, ‖u - a‖ ^ (2 * p)) = C₁) :
    p + 2 ≤ A.card := by
  rcases hdiff with ⟨a₁, ha₁, a₂, ha₂, hne⟩
  set N := A.card
  let e := A.equivFin
  let a : Fin N → EuclideanSpace ℝ (Fin 2) := fun i => (e.symm i : EuclideanSpace ℝ (Fin 2))
  have ha : ∃ i : Fin N, a i ≠ 0 := by
    use e ⟨a₁, ha₁⟩
    have : a (e ⟨a₁, ha₁⟩) = a₁ := by
      dsimp [a]
      rw [Equiv.symm_apply_apply]
    rw [this]
    exact hA0 a₁ ha₁
  have hconst : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ‖x - 0‖ = 1 →
      (∑ i, ‖x - a i‖ ^ (2 * p)) = K := by
    rcases hC₁ with ⟨C₁, hC₁⟩
    use C₁
    intro x hx
    rw [sub_zero] at hx
    have hsum : (∑ y ∈ A, ‖x - y‖ ^ (2 * p)) = ∑ i, ‖x - a i‖ ^ (2 * p) := by
      rw [← Finset.sum_coe_sort]
      exact ((Finset.equivFin A).symm.sum_comp (fun y : A => ‖x - (y : EuclideanSpace ℝ (Fin 2))‖ ^ (2 * p))).symm
    rw [← hsum]
    exact hC₁ x hx
  have hrig := constant_distance_potential_planar_rigidity p N (by omega) a 0 1 (by norm_num) ha hconst
  have hle : p + 1 ≤ N := by
    have h1 := hrig.1
    have h2 : {i : Fin N | a i ≠ 0}.ncard ≤ N := by
      have hsub : {i : Fin N | a i ≠ 0} ⊆ Set.univ := Set.subset_univ _
      have := Set.ncard_le_ncard hsub
      rw [Set.ncard_univ] at this
      simpa using this
    omega
  have hne_N : N ≠ p + 1 := by
    intro hN
    obtain ⟨-, b, hb, hnorm, -⟩ := hrig.2 hN
    have h1 : ‖a₁‖ = b := by
      have : ‖a (e ⟨a₁, ha₁⟩) - 0‖ = b := hnorm (e ⟨a₁, ha₁⟩)
      rw [sub_zero] at this
      have heq : a (e ⟨a₁, ha₁⟩) = a₁ := by
        dsimp [a]
        rw [Equiv.symm_apply_apply]
      rwa [heq] at this
    have h2 : ‖a₂‖ = b := by
      have : ‖a (e ⟨a₂, ha₂⟩) - 0‖ = b := hnorm (e ⟨a₂, ha₂⟩)
      rw [sub_zero] at this
      have heq : a (e ⟨a₂, ha₂⟩) = a₂ := by
        dsimp [a]
        rw [Equiv.symm_apply_apply]
      rwa [heq] at this
    exact hne (h1.trans h2.symm)
  omega
