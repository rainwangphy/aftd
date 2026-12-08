import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.MinimalZeroSumMergePair

/-!
# minimal_zero_sum_merge_new_support

Topic: elementary_number_theory   Node: c4cfbcbec93c

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

Merging distinct repeated terms whose sum is new increases the support size by one and decreases the length by one.
-/

open Multiset

theorem minimal_zero_sum_merge_new_support {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (s : Multiset G) (a b : G) (h : multiset_is_minimal_zero_sum s)
    (hab : a ≠ b) (ha : 2 ≤ s.count a) (hb : 2 ≤ s.count b) (hn : a+b ∉ s) :
    ∃ t : Multiset G, multiset_is_minimal_zero_sum t ∧ t.card+1=s.card ∧
      t.toFinset = insert (a+b) s.toFinset := by
  let r := (s.erase a).erase b
  have ham : a ∈ s := Multiset.count_pos.mp (by omega)
  have hbm : b ∈ s.erase a := (Multiset.mem_erase_of_ne hab.symm).2 (Multiset.count_pos.mp (by omega))
  have he : a ::ₘ b ::ₘ r = s := by
    rw [show b ::ₘ r = s.erase a from Multiset.cons_erase hbm, Multiset.cons_erase ham]
  have hra : a ∈ r := by
    apply (Multiset.mem_erase_of_ne hab).2
    apply Multiset.count_pos.mp
    rw [Multiset.count_erase_self]
    omega
  have hrb : b ∈ r := by
    apply Multiset.count_pos.mp
    dsimp [r]
    rw [Multiset.count_erase_self,Multiset.count_erase_of_ne hab.symm]
    omega
  have hfin : r.toFinset=s.toFinset := by
    rw [←he]
    ext z
    simp only [Multiset.mem_toFinset,Multiset.mem_cons]
    constructor
    · exact fun hz => Or.inr (Or.inr hz)
    · rintro (rfl | rfl | hz)
      · exact hra
      · exact hrb
      · exact hz
  refine ⟨(a+b) ::ₘ r, minimal_zero_sum_merge_pair a b r (he.symm ▸ h),?_,?_⟩
  · rw [← he]
    simp
  · simp [hfin]
