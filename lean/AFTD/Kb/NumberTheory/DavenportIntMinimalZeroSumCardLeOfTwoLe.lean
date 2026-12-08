import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.IntegerIntervalAtomCardLe
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# davenport_int_minimal_zero_sum_card_le_of_two_le

Topic: elementary_number_theory   Node: b372ebbbfa31

Provenance: helper lemma.

For m≥2, a minimal zero-sum multiset of integers in [−m,m] has length at most 2m−1.
-/

open Multiset

theorem davenport_int_minimal_zero_sum_card_le_of_two_le (m : ℕ) (hm : 2 ≤ m) (s : Multiset ℤ)
    (hmin : multiset_is_minimal_zero_sum s) (hbox : ∀ x ∈ s, x ∈ Finset.Icc (-(m:ℤ)) (m:ℤ)) :
    s.card ≤ 2*m-1 := by
  classical
  have hpos : 0 < (m:ℤ)-1 := by omega
  have hb := fun x hx => Finset.mem_Icc.mp (hbox x hx)
  by_cases hp : (m:ℤ) ∈ s
  · by_cases hn : -(m:ℤ) ∈ s
    · have hne : -(m:ℤ) ≠ (m:ℤ) := by omega
      obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hp
      have hn' : -(m:ℤ) ∈ t := by simpa [ht,hne] using hn
      have hle : ((m:ℤ) ::ₘ {-(m:ℤ)}) ≤ s := ht ▸
        Multiset.cons_le_cons _ (Multiset.singleton_le.mpr hn')
      have he := hmin.2.2 _ hle (by simp) (by simp)
      rw [←he]
      simp
      omega
    · have H := integer_interval_atom_card_le (m:ℤ) ((m:ℤ)-1) (by omega) hpos s hmin (by
        intro x hx
        have := hb x hx
        have h : x ≠ -(m:ℤ) := fun e => hn (e ▸ hx)
        constructor <;> omega)
      omega
  · have H := integer_interval_atom_card_le ((m:ℤ)-1) (m:ℤ) hpos (by omega) s hmin (by
      intro x hx
      have := hb x hx
      have h : x ≠ (m:ℤ) := fun e => hp (e ▸ hx)
      constructor <;> omega)
    omega
