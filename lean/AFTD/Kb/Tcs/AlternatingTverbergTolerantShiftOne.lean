import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergToleranceUpperBound
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_tolerant_shift_one

Topic: combinatorics   Node: ba160a5f25fb

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For r ≥ 2, if n points guarantee tolerance t then n+r points guarantee tolerance t+1.
-/

set_option maxHeartbeats 1200000

/-- For r ≥ 2, if n points guarantee tolerance t then n+r points guarantee tolerance t+1. -/
theorem alternating_tverberg_tolerant_shift_one {d r t n : ℕ} (hr : 2 ≤ r)
    (h : alternating_tverberg_tolerant d r t n) :
    alternating_tverberg_tolerant d r (t+1) (n+r) := by
  intro p hp Y hY
  have hsplit : ∃ B : Finset (Fin (n+r)), B.card ≤ 1 ∧ (Y \ B).card ≤ t := by
    by_cases hne : Y.Nonempty
    · obtain ⟨j, hj⟩ := hne
      refine ⟨{j}, by simp, ?_⟩
      rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hj]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, by simp, by simp⟩
  obtain ⟨B, hB, hrem⟩ := hsplit
  have hsub : ∀ U : Finset (Fin (n+r)), U.card ≤ 1 →
      ∃ s : Fin n ↪o Fin (n+r),
        (∀ k, (s k).val % r = k.val % r) ∧ (∀ k, s k ∉ U) := by
    have hs := alternating_tverberg_tolerance_upper_bound_subsequence r 1 n hr
    rw [Nat.mul_one] at hs
    exact hs
  obtain ⟨s, hres, havoid⟩ := hsub B hB
  let Z := Finset.univ.filter fun k : Fin n => s k ∈ Y
  have hZ : Z.card ≤ t := by
    refine le_trans (Finset.card_le_card_of_injOn s ?_ (s.injective.injOn)) hrem
    intro k hk
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hk).2, havoid k⟩
  have hq : is_order_type_homogeneous d n (fun k => p (s k)) := by
    rcases hp with hp | hp
    · exact Or.inl fun f => hp (f.comp s)
    · exact Or.inr fun f => hp (f.comp s)
  obtain ⟨x, hx⟩ := h _ hq Z hZ
  refine ⟨x, Set.mem_iInter.mpr fun i => ?_⟩
  refine convexHull_mono ?_ (Set.mem_iInter.mp hx i)
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨s k, ⟨(hres k).trans hk.1, fun hbad =>
    hk.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)⟩, rfl⟩
