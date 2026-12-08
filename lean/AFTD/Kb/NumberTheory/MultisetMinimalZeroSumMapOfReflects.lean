import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap

/-!
# multiset_minimal_zero_sum_map_of_reflects

Topic: elementary_number_theory   Node: be553e802ea6

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

An additive projection preserves minimality when it detects zero sums on all submultisets of the given atom.
-/

open Multiset

theorem multiset_minimal_zero_sum_map_of_reflects
    {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] (f : G →+ H) (s : Multiset G)
    (hs : multiset_is_minimal_zero_sum s) (href : ∀ t ≤ s, f t.sum = 0 → t.sum=0) :
    multiset_is_minimal_zero_sum (s.map f) := by
  obtain ⟨hne,hzero,hmin⟩ := hs
  refine ⟨by simpa using hne,?_,?_⟩
  · rw [← f.map_multiset_sum,hzero,f.map_zero]
  · intro t ht htn hts
    obtain ⟨u,hu,rfl⟩ := submultiset_lifts_through_map f s t ht
    have e := hmin u hu (by simpa using htn) (href u hu (by rwa [f.map_multiset_sum]))
    rw [e]
