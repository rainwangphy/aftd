import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# borda_monotone_rank_subset_bound

Topic: social_choice   Node: aa2392fa691a

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1. Subset bound used to test score capacities per voter.

For a finite subset A of Fin n, a natural-valued function f injective on A and a nondecreasing function g from naturals to naturals, the sum of g(f(i)) over i in A is at least the sum of g on the first |A| natural numbers starting at zero.
-/

open Finset

theorem borda_monotone_rank_subset_bound (n : ℕ) (A : Finset (Fin n)) (f : Fin n → ℕ)
    (hf : Set.InjOn f A) (g : ℕ → ℕ) (hg : Monotone g) :
    (∑ j ∈ range A.card, g j) ≤ ∑ i ∈ A, g (f i) := by
  let S := A.image f
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have lt (i : Fin S.card) : i.val ≤ e i := by
    have b : (Iio i).card ≤ (range (e i)).card := by
      refine card_le_card_of_injOn e ?_ e.injective.injOn
      intro j hj
      exact mem_range.mpr (e.strictMono (mem_Iio.mp hj))
    rwa [Fin.card_Iio,card_range] at b
  have eq : S.card = A.card := card_image_of_injOn hf
  rw [← sum_image (f:=g) hf,← eq,← Fin.sum_univ_eq_sum_range]
  calc
    _ ≤ ∑ i, g (e i) := sum_le_sum (fun i _ => hg (lt i))
    _ = ∑ j ∈ S, g j := by
      rw [← sum_image (f:=g) e.injective.injOn]
      exact congrArg (fun t => ∑ j ∈ t, g j) (S.image_orderEmbOfFin_univ rfl)
