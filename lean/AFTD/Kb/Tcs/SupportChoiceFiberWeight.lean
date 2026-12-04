import AFTD.Prelude
import AFTD.Kb.Tcs.SupportChoiceFiberCard

/-!
# support_choice_fiber_weight

Topic: combinatorics   Node: b05110544d40

Provenance: helper lemma. Finite support-cover counting toward arXiv:2612.00371, Conjecture 8.2.

For a fixed set of support classes, the sum of q to the size of each permitted color choice is the product over classes of q times the number of permitted colors.
-/

open Finset

theorem support_choice_fiber_weight {K C : Type*} [Fintype K] [Fintype C]
    [DecidableEq K] [DecidableEq C] (T : Finset K) (valid : K → Finset C) (q : ℝ) :
    (∑ X ∈ support_choice_fiber T valid, q ^ X.card) =
      ∏ i ∈ T, ((valid i).card : ℝ) * q := by
  classical
  have hcard (X : Finset (K × C)) (hX : X ∈ support_choice_fiber T valid) : X.card = T.card := by
    simp only [support_choice_fiber, mem_filter, mem_univ, true_and] at hX
    have hinj : Set.InjOn Prod.fst (X : Set (K × C)) := by
      intro a ha b hb hab
      exact hX.2.2 a ha b hb hab
    have h := Finset.card_image_of_injOn hinj
    rw [hX.1] at h
    exact h.symm
  calc
    _ = ∑ _X ∈ support_choice_fiber T valid, q ^ T.card := by
      apply Finset.sum_congr rfl
      intro X hX
      rw [hcard X hX]
    _ = ((support_choice_fiber T valid).card : ℝ) * q ^ T.card := by simp
    _ = ((∏ i ∈ T, (valid i).card : ℕ) : ℝ) * q ^ T.card := by rw [support_choice_fiber_card]
    _ = ∏ i ∈ T, ((valid i).card : ℝ) * q := by
      rw [Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_const]
