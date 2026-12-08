import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# integer_zero_free_partial_sums

Topic: elementary_number_theory   Node: 10c1f779135a

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

A zero-sum-free integer sequence admits distinct subsums in the bounding interval when its total lies there. Remove a term of the same sign as the remaining total.
-/

open Multiset

theorem integer_zero_free_partial_sums (M N : ℤ) (hM : 0 < M) (hN : 0 < N)
    (s : Multiset ℤ) (hf : ∀ t ≤ s, t.sum = 0 → t = 0)
    (hb : ∀ a ∈ s, -N ≤ a ∧ a ≤ M) (hs : 1-M ≤ s.sum ∧ s.sum ≤ N) :
    ∃ U : Finset ℤ, U.card = s.card+1 ∧ U ⊆ Finset.Icc (1-M) N ∧
      ∀ z ∈ U, ∃ t ≤ s, t.sum = z := by
  classical
  by_cases hzero : s = 0
  · subst s
    refine ⟨{0},by simp,?_,?_⟩
    · simp only [Finset.singleton_subset_iff, Finset.mem_Icc]
      omega
    · simp
  have hn : s.sum ≠ 0 := fun h => hzero (hf _ le_rfl h)
  obtain ⟨a,ha,has⟩ : ∃ a ∈ s, (0 < s.sum ∧ 0 < a) ∨ (s.sum < 0 ∧ a < 0) := by
    by_cases h : 0 < s.sum
    · by_contra! bad
      have hall : ∀ a ∈ s, a ≤ 0 := by
        intro a ha
        have H := bad a ha
        omega
      have := Multiset.sum_le_card_nsmul s 0 hall
      simp at this
      omega
    · have hn' : s.sum < 0 := by omega
      by_contra! bad
      have hall : ∀ a ∈ s, 0 ≤ a := by
        intro a ha
        have H := bad a ha
        omega
      have := Multiset.sum_nonneg hall
      omega
  let r := s.erase a
  have hr : r < s := Multiset.erase_lt.mpr ha
  have he : a ::ₘ r = s := Multiset.cons_erase ha
  have hsum : a + r.sum = s.sum := by rw [← Multiset.sum_cons,he]
  have hab := hb a ha
  have hrs : 1-M ≤ r.sum ∧ r.sum ≤ N := by rcases has with H|H <;> constructor <;> omega
  obtain ⟨U,hc,hU,hw⟩ := integer_zero_free_partial_sums M N hM hN r
    (fun t ht => hf t (ht.trans hr.le)) (fun a h => hb a (Multiset.mem_of_le hr.le h)) hrs
  have fresh : s.sum ∉ U := by
    intro h
    obtain ⟨t,ht,heq⟩ := hw _ h
    obtain ⟨u,htu⟩ := Multiset.le_iff_exists_add.mp (ht.trans hr.le)
    have hu : u.sum=0 := by
      have H := congrArg Multiset.sum htu
      rw [Multiset.sum_add] at H
      omega
    have hu0 := hf u (htu ▸ Multiset.le_add_left _ _) hu
    rw [hu0,add_zero] at htu
    exact (ht.trans_lt hr).ne htu.symm
  refine ⟨insert s.sum U,?_,?_,?_⟩
  · rw [Finset.card_insert_of_notMem fresh,hc,← he,Multiset.card_cons]
  · exact Finset.insert_subset (Finset.mem_Icc.mpr hs) hU
  · intro z hz
    rcases Finset.mem_insert.mp hz with e|e
    · exact ⟨s,le_rfl,e.symm⟩
    · obtain ⟨t,ht,he⟩ := hw _ e
      exact ⟨t,ht.trans hr.le,he⟩
termination_by s.card
decreasing_by exact Multiset.card_lt_card hr
