import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergWeakTests
import AFTD.Kb.Tcs.AlternatingTverbergManyTight
import AFTD.Kb.Tcs.OrderTypeHomogeneousZeros
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# alternating_tverberg_saturated_tests

Topic: combinatorics   Node: 6d5e25d79ea9

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Suppose d+1 sets of at least d+1 rows each in a homogeneous sequence admit separating halfspaces and any d of their hulls intersect. Then weak affine tests of pointwise negative sum can be chosen with exactly d equalities per column, all on designated rows.
-/

set_option maxHeartbeats 1600000

/-- Suppose d+1 sets of at least d+1 rows each in a homogeneous sequence admit separating halfspaces and any d of their hulls intersect. Then weak affine tests of pointwise negative sum can be chosen with exactly d equalities per column, all on designated rows. -/
theorem alternating_tverberg_saturated_tests {d m : ℕ} (hd : 1 ≤ d)
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (P : Fin m → Fin (d+1) → Prop)
    (hq : ∀ i, ∃ f : Fin (d+1) ↪o Fin m, ∀ j, P (f j) i)
    (hmin : ∀ i, ∃ x, ∀ l, l ≠ i → x ∈ convexHull ℝ (p '' {j | P j l}))
    (D : Fin (d+1) → (Fin d → ℝ) →L[ℝ] ℝ) (c : Fin (d+1) → ℝ)
    (he : ∀ x, ∃ i, D i x ≤ c i)
    (hg : ∀ j i, P j i → c i < D i (p j)) :
    ∃ (F : Fin (d+1) → (Fin d → ℝ) →L[ℝ] ℝ) (a : Fin (d+1) → ℝ),
      (∀ x, (∑ i, (F i x - a i)) < 0) ∧
      (∀ j i, P j i → a i ≤ F i (p j)) ∧
      (∀ i, (Finset.univ.filter fun j => F i (p j) = a i).card = d) ∧
      (∀ j i, F i (p j) = a i → P j i) := by
  classical
  obtain ⟨L,b,hL,hb⟩ := alternating_tverberg_weak_tests (show 2 ≤ d+1 by omega) p P D c he hg
  obtain ⟨F,a,S,hf,hg',hz,hs⟩ := alternating_tverberg_many_tight p hp P P
    (fun _ _ h => h) hq L b hL hb
  let col (i : Fin (d+1)) := Finset.univ.filter fun j => (j,i) ∈ S
  let Z (i) := Finset.univ.filter fun j => F i (p j) = a i
  have hle (i) : (Z i).card ≤ d := by
    apply order_type_homogeneous_zeros p hp
    obtain ⟨x,hx⟩ := hmin i
    refine ⟨x,fun h => ?_⟩
    apply (hf x).not_ge
    refine Finset.sum_nonneg fun j _ => sub_nonneg.mpr ?_
    by_cases hj : j = i
    · subst j
      exact h.ge
    refine convexHull_min (t := {y | a j ≤ F j y}) ?_
      (convex_halfSpace_ge (F j).toLinearMap.isLinear _) (hx j hj)
    rintro _ ⟨l,hl,rfl⟩
    exact hg' _ _ hl
  have sub (i) : col i ⊆ Z i := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hz (j,i) (Finset.mem_filter.mp hj).2).2⟩
  have hsum : S.card = ∑ i, (col i).card := by
    calc
      _ = ∑ z : Fin m × Fin (d+1), if z ∈ S then (1 : ℕ) else 0 := by simp
      _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_comm]; simp [col]
  have heq (i) : (col i).card = d := by
    apply le_antisymm ((Finset.card_le_card (sub i)).trans (hle i))
    by_contra! h
    have lt : (∑ j, (col j).card) < ∑ _j : Fin (d+1), d :=
      Finset.sum_lt_sum (fun j _ => (Finset.card_le_card (sub j)).trans (hle j))
        ⟨i,Finset.mem_univ _,h⟩
    rw [← hsum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at lt
    rw [Nat.mul_succ (d+1) d] at hs
    omega
  have same (i) : col i = Z i :=
    Finset.eq_of_subset_of_card_le (sub i) ((hle i).trans (heq i).ge)
  refine ⟨F,a,hf,hg',fun i => (congrArg Finset.card (same i)).symm.trans (heq i),?_⟩
  intro j i hj
  have hm : j ∈ col i := (same i).symm ▸ (show j ∈ Z i from
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  exact (hz (j,i) (Finset.mem_filter.mp hm).2).1
