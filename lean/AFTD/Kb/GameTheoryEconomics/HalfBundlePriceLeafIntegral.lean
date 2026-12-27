import AFTD.Prelude

/-!
# half_bundle_price_leaf_integral

Topic: fair_division   Node: 953be33a75f1

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

In any nonnegative finite transportation matrix with row sums three, column sums two and a leaf in every nonempty subset of the positive entries, each entry is zero, one or two.
-/

open Finset

theorem half_bundle_price_leaf_integral
    {I G : Type} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
    (y : I → G → ℝ) (hy : ∀ i j, 0 ≤ y i j)
    (hr : ∀ i, (∑ j, y i j) = 3) (hc : ∀ j, (∑ i, y i j) = 2)
    (peel : ∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < y e.1 e.2) →
      ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e)) :
    ∀ i j, y i j = 0 ∨ y i j = 1 ∨ y i j = 2 := by
  classical
  have recover (A : Type) [Fintype A] [DecidableEq A] (v : A → ℝ) (a : A) (n : ℤ)
      (hs : (∑ x, v x) = (n : ℝ))
      (ho : ∀ x, x ≠ a → ∃ z : ℤ, v x = (z : ℝ)) :
      ∃ z : ℤ, v a = (z : ℝ) := by
    have he : (∑ x ∈ univ.erase a, v x) = ((∑ x ∈ univ.erase a, ⌊v x⌋ : ℤ) : ℝ) := by
      rw [Int.cast_sum]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨z,hz⟩ := ho x (mem_erase.mp hx).1
      rw [hz,Int.floor_intCast]
    refine ⟨n - ∑ x ∈ univ.erase a, ⌊v x⌋, ?_⟩
    rw [Int.cast_sub,← he,← hs,← sum_erase_add univ v (mem_univ a)]
    ring
  let E := univ.filter fun e : I × G => ¬ ∃ z : ℤ, y e.1 e.2 = (z : ℝ)
  have memE (i : I) (j : G) : (i,j) ∈ E ↔ ¬ ∃ z : ℤ, y i j = (z : ℝ) := by
    simp only [E,mem_filter,mem_univ,true_and]
  have pos (e : I × G) (he : e ∈ E) : 0 < y e.1 e.2 := by
    apply lt_of_le_of_ne (hy e.1 e.2)
    intro hz
    exact (memE e.1 e.2).mp he ⟨0,by rw [Int.cast_zero]; exact hz.symm⟩
  have integral (i : I) (j : G) : ∃ z : ℤ, y i j = (z : ℝ) := by
    by_contra h
    obtain ⟨e,he,hl⟩ := peel E ⟨(i,j),(memE i j).mpr h⟩ pos
    apply (memE e.1 e.2).mp he
    rcases hl with row | col
    · refine recover G (y e.1) e.2 3 (by simpa using hr e.1) ?_
      intro x hne
      by_contra hx
      exact hne (congrArg Prod.snd (row (e.1,x) ((memE e.1 x).mpr hx) rfl))
    · refine recover I (fun x => y x e.2) e.1 2 (by simpa using hc e.2) ?_
      intro x hne
      by_contra hx
      exact hne (congrArg Prod.fst (col (x,e.2) ((memE x e.2).mpr hx) rfl))
  intro i j
  have h₀ := hy i j
  have h₂ : y i j ≤ 2 :=
    (single_le_sum (f := fun x => y x j) (fun x _ => hy x j) (mem_univ i)).trans (hc j).le
  obtain ⟨z,hz⟩ := integral i j
  rw [hz] at h₀ h₂ ⊢
  have z₀ : 0 ≤ z := by exact_mod_cast h₀
  have z₂ : z ≤ 2 := by exact_mod_cast h₂
  interval_cases z <;> norm_num
