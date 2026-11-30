import AFTD.Prelude
import AFTD.Kb.Tcs.IsBh

/-!
# is_bh_of_le

Topic: combinatorics   Node: f154ef9d281a

Provenance: formalization of a published result. Source: arXiv:2611.01871 Sec. 1, line 98

If h and r are natural numbers with r ≤ h, and A ⊆ ℕ is a nonempty B_h set of natural numbers, then A is also a B_r set.
-/

/-- Every nonempty B_h set of natural numbers is also a B_r set for all r ≤ h. -/
theorem is_bh_of_le (h r : ℕ) (hr : r ≤ h) (A : Set ℕ) (hne : A.Nonempty) (hA : is_bh h A) :
    is_bh r A := by
  obtain ⟨a, ha⟩ := hne
  intro s t hs ht hsc htc hsum
  have hmem1 : ∀ x ∈ s + Multiset.replicate (h - r) a, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hxs | hxr
    · exact hs x hxs
    · rw [Multiset.mem_replicate] at hxr
      rw [hxr.2]
      exact ha
  have hmem2 : ∀ x ∈ t + Multiset.replicate (h - r) a, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with hxs | hxr
    · exact ht x hxs
    · rw [Multiset.mem_replicate] at hxr
      rw [hxr.2]
      exact ha
  have hcard1 : (s + Multiset.replicate (h - r) a).card = h := by
    rw [Multiset.card_add, Multiset.card_replicate, hsc]
    omega
  have hcard2 : (t + Multiset.replicate (h - r) a).card = h := by
    rw [Multiset.card_add, Multiset.card_replicate, htc]
    omega
  have hsum' : (s + Multiset.replicate (h - r) a).sum = (t + Multiset.replicate (h - r) a).sum := by
    rw [Multiset.sum_add, Multiset.sum_add, Multiset.sum_replicate, hsum]
  have key := hA _ _ hmem1 hmem2 hcard1 hcard2 hsum'
  exact add_right_cancel key
