import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.IntegerZeroFreePartialSums
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# integer_interval_atom_card_le

Topic: elementary_number_theory   Node: d25ad27fea5b

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

An integer atom in the interval from −N to M has length at most M+N. Insert its successive distinct subsums into an interval of that cardinality.
-/

open Multiset

theorem integer_interval_atom_card_le (M N : ℤ) (hM : 0 < M) (hN : 0 < N)
    (s : Multiset ℤ) (hmin : multiset_is_minimal_zero_sum s)
    (hb : ∀ a ∈ s, -N ≤ a ∧ a ≤ M) : (s.card : ℤ) ≤ M+N := by
  classical
  obtain ⟨hne,hs,hmin⟩ := hmin
  by_cases hex : ∃ a ∈ s, a < 0
  · obtain ⟨a,ha,han⟩ := hex
    obtain ⟨r,he⟩ := Multiset.exists_cons_of_mem ha
    have hr : r < s := he ▸ Multiset.lt_cons_self r a
    have hsum : a + r.sum = s.sum := by rw [← Multiset.sum_cons,← he]
    have hb' := hb a ha
    obtain ⟨U,hc,hU,_⟩ := integer_zero_free_partial_sums M N hM hN r (by
      intro t ht hz
      by_contra hn
      exact (ht.trans_lt hr).ne (hmin t (ht.trans hr.le) hn hz))
      (fun a ha => hb a (Multiset.mem_of_le hr.le ha)) (by constructor <;> omega)
    have hcard := Finset.card_le_card hU
    rw [Int.card_Icc,hc] at hcard
    rw [he,Multiset.card_cons]
    omega
  · push_neg at hex
    obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have ha0 := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero hex hs a ha
    have ht : ({a} : Multiset ℤ) = s := hmin _ (Multiset.singleton_le.mpr ha)
      (by simp) (by simpa using ha0)
    rw [←ht]
    simp only [Multiset.card_singleton,Nat.cast_one]
    omega
