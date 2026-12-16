import AFTD.Prelude
import AFTD.Kb.Tcs.IsB3Set

/-!
# b3_proper_expression_not_mem

Topic: combinatorics   Node: ddd8b8481ca0

Provenance: helper lemma. arXiv:2612.20231

If A is a B_3 set in an additive commutative group, and a, b, c in A satisfy c ≠ a and c ≠ b, then a + b - c ∉ A.
-/

/-- A proper expression a + b - c with c not in {a, b} from a B_3 set cannot lie in the set. -/
theorem b3_proper_expression_not_mem {G : Type*} [AddCommGroup G] (A : Set G)
    (hA : is_b3_set A) {a b c : G} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (h_proper : c ≠ a ∧ c ≠ b) : a + b - c ∉ A := by
  intro hd
  have hs_mem : ∀ x ∈ (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset G), x ∈ A := by
    intro x hx
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have ht_mem : ∀ x ∈ (c ::ₘ c ::ₘ (a + b - c) ::ₘ 0 : Multiset G), x ∈ A := by
    intro x hx
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hc
    · exact hc
    · exact hd
  have hs_card : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset G).card = 3 := by simp
  have ht_card : (c ::ₘ c ::ₘ (a + b - c) ::ₘ 0 : Multiset G).card = 3 := by simp
  have hsum : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset G).sum =
      (c ::ₘ c ::ₘ (a + b - c) ::ₘ 0 : Multiset G).sum := by
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
    abel
  have h_eq : (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset G) = c ::ₘ c ::ₘ (a + b - c) ::ₘ 0 :=
    hA _ _ hs_mem ht_mem hs_card ht_card hsum
  classical
  have h_cnt_s : Multiset.count c (a ::ₘ b ::ₘ c ::ₘ 0 : Multiset G) = 1 := by
    rw [Multiset.count_cons_of_ne h_proper.1]
    rw [Multiset.count_cons_of_ne h_proper.2]
    rw [Multiset.count_cons_self]
    simp
  have h_cnt_t : 2 ≤ Multiset.count c (c ::ₘ c ::ₘ (a + b - c) ::ₘ 0 : Multiset G) := by
    rw [Multiset.count_cons_self, Multiset.count_cons_self]
    omega
  rw [h_eq] at h_cnt_s
  omega
