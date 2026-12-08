import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum

/-!
# minimal_zero_sum_merge_pair

Topic: elementary_number_theory   Node: 5a416f90f57a

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

Replacing two terms of a minimal zero-sum sequence by their sum preserves minimality. A subsequence using the merged term lifts by replacing it with both summands.
-/

open Multiset

theorem minimal_zero_sum_merge_pair {G : Type*} [AddCommMonoid G] (a b : G) (r : Multiset G)
    (h : multiset_is_minimal_zero_sum (a ::ₘ b ::ₘ r)) :
    multiset_is_minimal_zero_sum ((a+b) ::ₘ r) := by
  classical
  refine ⟨by simp, by simpa [add_assoc] using h.2.1, ?_⟩
  intro t ht hne hsum
  by_cases hz : a+b ∈ t
  · obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem hz
    have hu := (Multiset.cons_le_cons_iff _).1 ht
    have heq := h.2.2 (a ::ₘ b ::ₘ u) (Multiset.cons_le_cons _ (Multiset.cons_le_cons _ hu))
      (by simp) (by simpa [add_assoc] using hsum)
    simpa using heq
  · have hu := (Multiset.le_cons_of_notMem hz).1 ht
    have hlt : t < a ::ₘ b ::ₘ r := lt_of_le_of_lt (hu.trans (Multiset.le_cons_self _ _))
      (Multiset.lt_cons_self _ _)
    exact False.elim (hlt.ne (h.2.2 _ hlt.le hne hsum))
