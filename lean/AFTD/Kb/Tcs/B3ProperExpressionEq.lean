import AFTD.Prelude
import AFTD.Kb.Tcs.IsB3Set

/-!
# b3_proper_expression_eq

Topic: combinatorics   Node: da96cd054648

Provenance: helper lemma. arXiv:2612.20231

If A is a B_3 set in an additive commutative group, and a, b, c and a', b', c' are elements of A such that c ≠ a, c ≠ b, c' ≠ a', and c' ≠ b', then a + b - c = a' + b' - c' implies c = c' and {a, b} = {a', b'} as multisets.
-/

/-- Equality of two proper expressions from a B_3 set forces their subtrahends and unordered pairs of addends to match. -/
theorem b3_proper_expression_eq {G : Type*} [AddCommGroup G] (A : Set G)
    (hA : is_b3_set A) {a b c a' b' c' : G}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ha' : a' ∈ A) (hb' : b' ∈ A) (hc' : c' ∈ A)
    (h_proper : c ≠ a ∧ c ≠ b) (h_proper' : c' ≠ a' ∧ c' ≠ b')
    (heq : a + b - c = a' + b' - c') :
    c = c' ∧ ({a, b} : Multiset G) = {a', b'} := by
  classical
  have hsum :
      (a ::ₘ b ::ₘ c' ::ₘ 0 : Multiset G).sum =
        (a' ::ₘ b' ::ₘ c ::ₘ 0 : Multiset G).sum := by
    have h := congrArg (fun x : G => x + c + c') heq
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  have hmemA1 : ∀ x ∈ (a ::ₘ b ::ₘ c' ::ₘ 0 : Multiset G), x ∈ A := by
    intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact ha
    · exact hb
    · exact hc'
    · simp at hx
  have hmemA2 : ∀ x ∈ (a' ::ₘ b' ::ₘ c ::ₘ 0 : Multiset G), x ∈ A := by
    intro x hx
    simp only [Multiset.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · exact ha'
    · exact hb'
    · exact hc
    · simp at hx
  have hm := hA _ _ hmemA1 hmemA2 (by simp) (by simp) hsum
  have hmem_c' : c' ∈ (a' ::ₘ b' ::ₘ c ::ₘ 0 : Multiset G) := by
    rw [← hm]
    simp
  simp only [Multiset.mem_cons] at hmem_c'
  have hcc' : c = c' := by
    rcases hmem_c' with h | h | h | h
    · exact (h_proper'.1 h).elim
    · exact (h_proper'.2 h).elim
    · exact h.symm
    · simp at h
  subst c'
  have hm2 : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset G) = a' ::ₘ b' ::ₘ c ::ₘ 0 := hm
  have herase := congrArg (fun m : Multiset G => m.erase c) hm2
  refine ⟨rfl, ?_⟩
  simpa [Multiset.erase_cons_head, h_proper.1, h_proper.2, h_proper'.1, h_proper'.2,
    Ne.symm h_proper.1, Ne.symm h_proper.2, Ne.symm h_proper'.1,
    Ne.symm h_proper'.2] using herase
