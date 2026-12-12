import AFTD.Prelude

/-!
# even_card_inter_symmDiff

Topic: combinatorics   Node: 2ea297ab140d

Provenance: helper lemma. arXiv:2612.16887, Section 2

For any finite sets C, A, B, if the intersection cardinalities |C ∩ A| and |C ∩ B| are both even, then the intersection cardinality |C ∩ (A ∆ B)| of C with their symmetric difference is also even.
-/

open scoped symmDiff

private lemma even_card_inter_symmDiff_aux {α : Type*} [DecidableEq α] (s t : Finset α)
    (hs : Even s.card) (ht : Even t.card) : Even (s ∆ t).card := by
  rw [Finset.symmDiff_def]
  have hdisj : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hx').1
  rw [Finset.card_union_of_disjoint hdisj]
  have h1 : (s \ t).card + (s ∩ t).card = s.card :=
    Finset.card_sdiff_add_card_inter s t
  have h2 : (t \ s).card + (s ∩ t).card = t.card := by
    simpa [Finset.inter_comm] using Finset.card_sdiff_add_card_inter t s
  have ha : Even (s \ t).card ↔ Even (s ∩ t).card := by
    rw [← h1] at hs
    exact Nat.even_add.mp hs
  have hb : Even (t \ s).card ↔ Even (s ∩ t).card := by
    rw [← h2] at ht
    exact Nat.even_add.mp ht
  exact Nat.even_add.mpr (ha.trans hb.symm)

open scoped symmDiff in
/-- If a set has even intersection size with two sets, it also has even intersection size with their symmetric difference. -/
theorem even_card_inter_symmDiff {α : Type*} [DecidableEq α] (C A B : Finset α)
    (hCA : Even (C ∩ A).card) (hCB : Even (C ∩ B).card) :
    Even (C ∩ (A ∆ B)).card := by
  have hEq : C ∩ (A ∆ B) = (C ∩ A) ∆ (C ∩ B) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    tauto
  rw [hEq]
  exact even_card_inter_symmDiff_aux (C ∩ A) (C ∩ B) hCA hCB
