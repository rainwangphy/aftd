import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# additive_comparison_balance_iff

Topic: fair_division   Node: b29a6c67e816

Provenance: helper lemma. Finite-dimensional separation helper for efx_holder_balance_iff. IN-3724, OP-7.

For two collections P and E of ordered pairs of bundles of m goods, give each pair the difference of the two incidence vectors in the listed order. Some real item values make the first bundle strictly more valuable for every pair in P and give equal values on every pair in E if and only if the convex hull of the differences for P is disjoint from the real linear span of the differences for E.
-/

theorem additive_comparison_balance_iff {m : ℕ}
    (P E : Set (Finset (Fin m) × Finset (Fin m))) :
    let V := fun (a : Finset (Fin m) × Finset (Fin m)) =>
      (∑ x ∈ a.1, Pi.single x (1 : ℝ)) - ∑ x ∈ a.2, Pi.single x (1 : ℝ)
    (∃ u : Fin m → ℝ,
      (∀ a ∈ P, additive_valuation u a.2 < additive_valuation u a.1) ∧
      (∀ a ∈ E, additive_valuation u a.1 = additive_valuation u a.2)) ↔
    Disjoint (convexHull ℝ (V '' P)) (↑(Submodule.span ℝ (V '' E)) : Set (Fin m → ℝ)) := by
  classical
  intro V
  let U := Submodule.span ℝ (V '' E)
  have eval (f : (Fin m → ℝ) →ₗ[ℝ] ℝ) (a : Finset (Fin m) × Finset (Fin m)) :
      f (V a) = additive_valuation (fun x => f (Pi.single x 1)) a.1 -
        additive_valuation (fun x => f (Pi.single x 1)) a.2 := by
    simp only [V, map_sub, map_sum, additive_valuation]
  constructor
  · rintro ⟨u, hp, he⟩
    let f : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y => ∑ x, y x * u x
        map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := by intros; simp [Finset.mul_sum, mul_assoc] }
    have unit : (fun x => f (Pi.single x 1)) = u := by
      funext x
      simp [f, Pi.single_apply]
    have sub : U ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      change f (V a) = 0
      rw [eval, unit, he a ha, sub_self]
    have pos : convexHull ℝ (V '' P) ⊆ {y | 0 < f y} := by
      apply convexHull_min _ (convex_halfSpace_gt f.isLinear 0)
      rintro _ ⟨a, ha, rfl⟩
      change 0 < f (V a)
      rw [eval, unit]
      exact sub_pos.mpr (hp a ha)
    exact Set.disjoint_left.mpr fun _ hy hu =>
      (ne_of_gt (show 0 < f _ from pos hy)) (LinearMap.mem_ker.mp (sub hu))
  · intro disj
    obtain ⟨f, a, b, hfa, hab, hfb⟩ := geometric_hahn_banach_closed_compact
      U.convex U.closed_of_finiteDimensional (convex_convexHull ℝ (V '' P))
      ((Set.toFinite P).image V |>.isCompact_convexHull ℝ) disj.symm
    have ha : 0 < a := by simpa using hfa 0 U.zero_mem
    have hz (y : Fin m → ℝ) (hy : y ∈ U) : f y = 0 := by
      by_contra hn
      have h := hfa _ (U.smul_mem (a / f y) hy)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ a hn] at h
      exact (lt_irrefl _ h)
    refine ⟨fun x => f (Pi.single x 1), ?_, ?_⟩
    · intro p hp
      have h := (ha.trans hab).trans (hfb _ (subset_convexHull ℝ _ (Set.mem_image_of_mem V hp)))
      exact sub_pos.mp ((eval f.toLinearMap p) ▸
        (show 0 < f.toLinearMap (V p) from h))
    · intro p hp
      apply sub_eq_zero.mp
      change additive_valuation (fun x => f.toLinearMap (Pi.single x 1)) p.1 -
        additive_valuation (fun x => f.toLinearMap (Pi.single x 1)) p.2 = 0
      rw [← eval]
      exact hz _ (Submodule.subset_span (Set.mem_image_of_mem V hp))
