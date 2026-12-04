import AFTD.Prelude
import AFTD.Kb.Tcs.SupportMinimalCoverCorrespondence
import AFTD.Kb.Tcs.SupportChoiceFiberWeight
import AFTD.Kb.Tcs.SupportChoiceFiberCard

/-!
# support_minimal_cover_weight_sum

Topic: combinatorics   Node: ed29dfb52ad7

Provenance: helper lemma. Finite support-cover counting toward arXiv:2612.00371, Conjecture 8.2.

The weighted sum over minimal color covers is the sum, over minimal support covers, of the product of the weighted color-class sizes.
-/

open Finset Classical
set_option maxHeartbeats 3000000

theorem support_minimal_cover_weight_sum
    {I K C : Type*} [Fintype K] [Fintype C] [DecidableEq I] [DecidableEq K] [DecidableEq C]
    (J : Finset I) (support : K → Finset I) (valid : K → Finset C) (q : ℝ) :
    (∑ X ∈ (Finset.univ : Finset (Finset (K × C))).filter
      (fun X => ts1521_color_cover J support valid X ∧ ∀ Y ⊂ X, ¬ ts1521_color_cover J support valid Y), q ^ X.card) =
    ∑ T ∈ (Finset.univ : Finset (Finset K)).filter
      (fun T => ts1521_index_cover J support T ∧ ∀ U ⊂ T, ¬ ts1521_index_cover J support U),
      ∏ i ∈ T, ((valid i).card : ℝ) * q := by
  classical
  let S : Finset (Finset (K × C)) := Finset.univ.filter
    (fun X => ts1521_color_cover J support valid X ∧ ∀ Y ⊂ X, ¬ ts1521_color_cover J support valid Y)
  let U : Finset (Finset K) := Finset.univ.filter
    (fun T => ts1521_index_cover J support T ∧ ∀ W ⊂ T, ¬ ts1521_index_cover J support W)
  let g : Finset (K × C) → Finset K := fun X => X.image Prod.fst
  have hmap : ∀ X ∈ S, g X ∈ U := by
    intro X hX
    have hx := (Finset.mem_filter.mp hX).2
    have hm := (support_minimal_cover_correspondence J support valid X).mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩
  have hfiber (T : Finset K) (hT : T ∈ U) :
      S.filter (fun X => g X = T) = support_choice_fiber T valid := by
    ext X
    simp only [S, g, support_choice_fiber, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx,hXT⟩
      obtain ⟨_, hv, hi⟩ := (support_minimal_cover_correspondence J support valid X).mp hx
      exact ⟨hXT,hv,hi⟩
    · rintro ⟨hXT,hv,hi⟩
      have hmin := (Finset.mem_filter.mp hT).2
      have hcover : ts1521_index_cover J support (X.image Prod.fst) ∧
          ∀ W ⊂ X.image Prod.fst, ¬ ts1521_index_cover J support W := by
        rw [hXT]
        exact hmin
      exact ⟨(support_minimal_cover_correspondence J support valid X).mpr ⟨hcover,hv,hi⟩,hXT⟩
  change (∑ X ∈ S, q ^ X.card) = ∑ T ∈ U, ∏ i ∈ T, ((valid i).card : ℝ) * q
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun X => q ^ X.card)]
  apply Finset.sum_congr rfl
  intro T hT
  rw [hfiber T hT, support_choice_fiber_weight]
