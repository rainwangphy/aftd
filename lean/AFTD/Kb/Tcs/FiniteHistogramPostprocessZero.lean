import AFTD.Prelude

/-!
# finite_histogram_postprocess_zero

Topic: graphs   Node: e0c7af0d8db7

Provenance: helper lemma. Finite postprocessing for the one-extra orbit-rank route to arXiv:2612.02091v1, Conjecture 4.4.

A rational linear combination of finite labelled histograms that vanishes in every bin also vanishes after any deterministic postprocessing of the bins.
-/

open Finset in
theorem finite_histogram_postprocess_zero
    {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq γ] [DecidableEq δ]
    (f : α → β → γ) (g : γ → δ) (a : α → ℚ)
    (hw : ∀ w : γ, ∑ x, a x * (((univ : Finset β).filter fun p => f x p = w).card : ℚ) = 0)
    (z : δ) :
    ∑ x, a x * (((univ : Finset β).filter fun p => g (f x p) = z).card : ℚ) = 0 := by
  classical
  let t : Finset γ := univ.filter fun w => g w = z
  have hs (x : α) :
      (∑ w ∈ t, (((univ : Finset β).filter fun p => f x p = w).card : ℚ)) =
        (((univ : Finset β).filter fun p => g (f x p) = z).card : ℚ) := by
    have h := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset β) t (f x)
    simp only [t, mem_filter, mem_univ, true_and] at h
    exact_mod_cast h
  calc
    (∑ x, a x * (((univ : Finset β).filter fun p => g (f x p) = z).card : ℚ)) =
        ∑ x, a x * (∑ w ∈ t, (((univ : Finset β).filter fun p => f x p = w).card : ℚ)) := by
          simp_rw [hs]
    _ = ∑ w ∈ t, ∑ x, a x * (((univ : Finset β).filter fun p => f x p = w).card : ℚ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
    _ = 0 := by simp [hw]
