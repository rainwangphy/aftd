import AFTD.Prelude

/-!
# submultiset_lifts_through_map

Topic: elementary_number_theory   Node: 9b81f39b8366

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

Every submultiset of a mapped multiset lifts to a submultiset of its domain.
-/

open Multiset

theorem submultiset_lifts_through_map {α β : Type*} (f : α → β) (s : Multiset α)
    (t : Multiset β) (h : t ≤ s.map f) : ∃ u ≤ s, u.map f = t := by
  classical
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    have ht : t = 0 := by simpa using h
    exact ⟨0,le_rfl,by simp [ht]⟩
  | @cons a s ih =>
    rw [Multiset.map_cons] at h
    by_cases ha : f a ∈ t
    · obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem ha
      obtain ⟨w,hw,rfl⟩ := ih u ((Multiset.cons_le_cons_iff _).mp h)
      exact ⟨a ::ₘ w,Multiset.cons_le_cons _ hw,by simp⟩
    · obtain ⟨w,hw,he⟩ := ih t ((Multiset.le_cons_of_notMem ha).mp h)
      exact ⟨w,hw.trans (Multiset.le_cons_self ..),he⟩
