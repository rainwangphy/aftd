import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# additive_oriented_tie_unique

Topic: fair_division   Node: bd98361b864b

Provenance: helper lemma. Helper for efx_column_ordered_ties in IN-3724, OP-7. Use the row independence obtained by efx_integer_independent_perturbation.

For a real item row with no integer dependence away from one good g, fix a pair of disjoint bundles A,B of equal value with g in A. Every two disjoint bundles of equal value are both empty, or equal A,B in one of the two orders.
-/

theorem additive_oriented_tie_unique {m : ℕ} (u : Fin m → ℝ) (g : Fin m)
    (hi : ∀ z : Fin m → ℤ, z g = 0 → (∑ x, (z x : ℝ) * u x) = 0 → z = 0)
    (A B : Finset (Fin m)) (ha : g ∈ A) (hab : Disjoint A B)
    (he : additive_valuation u A = additive_valuation u B)
    (C D : Finset (Fin m)) (hcd : Disjoint C D)
    (ht : additive_valuation u C = additive_valuation u D) :
    (C = ∅ ∧ D = ∅) ∨ (C = A ∧ D = B) ∨ (C = B ∧ D = A) := by
  classical
  let f (S : Finset (Fin m)) (x : Fin m) : ℤ := if x ∈ S then 1 else 0
  let c (S T : Finset (Fin m)) (x : Fin m) := f S x - f T x
  have hsum (S : Finset (Fin m)) :
      ∑ x, (f S x : ℝ) * u x = additive_valuation u S := by
    simp [f, additive_valuation, ite_mul]
  have hdiff (S T) : (∑ x, (c S T x : ℝ) * u x) =
      additive_valuation u S - additive_valuation u T := by
    simp only [c, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, hsum]
  have hg : g ∉ B := Finset.disjoint_left.mp hab ha
  have hval : c A B g = 1 := by simp [c, f, ha, hg]
  have eq : c C D = fun x => c C D g * c A B x := by
    have hz := hi (fun x => c C D x - c C D g * c A B x)
      (by simp [hval]) (by
        simp only [Int.cast_sub, Int.cast_mul, sub_mul, mul_assoc,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff, ht, he, sub_self, mul_zero])
    funext x
    exact sub_eq_zero.mp (congrFun hz x)
  have same (S T U W) (h : Disjoint S T) (k : Disjoint U W)
      (e : c S T = c U W) : S = U ∧ T = W := by
    have both (x : Fin m) : (x ∈ S ↔ x ∈ U) ∧ (x ∈ T ↔ x ∈ W) := by
      have a := congrFun e x
      have b : x ∈ S → x ∉ T := fun hx => Finset.disjoint_left.mp h hx
      have d : x ∈ U → x ∉ W := fun hx => Finset.disjoint_left.mp k hx
      simp only [c, f] at a
      split_ifs at a <;> first | contradiction | omega | tauto
    exact ⟨Finset.ext (fun x => (both x).1), Finset.ext (fun x => (both x).2)⟩
  by_cases hc : g ∈ C
  · have hd := Finset.disjoint_left.mp hcd hc
    right; left
    apply same C D A B hcd hab
    funext x
    have e := congrFun eq x
    simpa [c, f, hc, hd] using e
  by_cases hd : g ∈ D
  · right; right
    apply same C D B A hcd hab.symm
    funext x
    have e := congrFun eq x
    simpa [c, f, hc, hd] using e
  · left
    apply same C D ∅ ∅ hcd (by simp)
    funext x
    have e := congrFun eq x
    simpa [c, f, hc, hd] using e
