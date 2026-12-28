import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SatisfiesEqualTreatment
import AFTD.Kb.GameTheoryEconomics.HavocScore
import AFTD.Kb.GameTheoryEconomics.HavocCommitteeScore
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsHavocWinningCommittee

/-!
# havoc_violates_equal_treatment

Topic: social_choice   Node: 86e7aadefc33

Provenance: helper lemma. arXiv:2612.37812, Proof 4.5, lines 690-697

For any finite candidate type C with decidable equality and a linear order having at least two candidates, HAVOC does not satisfy equal treatment of identical candidates.
-/

/-- HAVOC violates equal treatment of identical candidates on any candidate type of size at least two. -/
theorem havoc_violates_equal_treatment (C : Type*) [Fintype C] [DecidableEq C] [LinearOrder C]
    (hC : 2 ≤ Fintype.card C) :
    ¬ satisfies_equal_treatment (C := C) := by
  open Finset in
  intro h_eq_treat
  obtain ⟨a, b, hab⟩ : ∃ a b : C, a < b := by
    have h1 : 1 < Fintype.card C := hC
    obtain ⟨a, b, hne⟩ := Fintype.exists_pair_of_one_lt_card h1
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h⟩
    · exact ⟨b, a, h⟩
  let A : Multiset (Finset C) := { {a, b} }
  have h_identical : ∀ B ∈ A, a ∈ B ↔ b ∈ B := by
    intro B hB
    dsimp [A] at hB
    rw [Multiset.mem_singleton] at hB
    subst hB
    simp
  have h_score_a : havoc_committee_score A {a} = 1 := by
    dsimp [havoc_committee_score, A]
    rw [sum_singleton]
    have h1 : a ∈ ({a, b} : Finset C) := mem_insert_self a _
    have h2 : ({a, b} : Finset C).filter (· < a) = ∅ := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl | rfl, hx⟩
      · exact lt_irrefl _ hx
      · exact not_lt_of_gt hab hx
    change ({if a ∈ ({a, b} : Finset C) then (1 : ℚ) / ((({a, b} : Finset C).filter (· < a)).card + 1) else 0} : Multiset ℚ).sum = 1
    rw [Multiset.sum_singleton]
    simp [h1, h2]
  have h_score_le_one : ∀ W' : Finset C, W'.card = 1 → havoc_committee_score A W' ≤ 1 := by
    intro W' hW'
    obtain ⟨c, rfl⟩ := card_eq_one.mp hW'
    dsimp [havoc_committee_score, A]
    rw [sum_singleton]
    change ({if c ∈ ({a, b} : Finset C) then (1 : ℚ) / ((({a, b} : Finset C).filter (· < c)).card + 1) else 0} : Multiset ℚ).sum ≤ 1
    rw [Multiset.sum_singleton]
    split_ifs
    · have : (1 : ℚ) ≤ ((({a, b} : Finset C).filter (· < c)).card + 1 : ℚ) := by
        exact_mod_cast Nat.le_add_left 1 _
      exact div_le_one_of_le₀ this (by linarith)
    · linarith
  have h_win_a : is_havoc_winning_committee A 1 {a} := by
    refine ⟨card_singleton a, ?_⟩
    intro W' hW'
    rw [h_score_a]
    exact h_score_le_one W' hW'
  have ha_in : a ∈ ({a} : Finset C) := mem_singleton_self a
  have hb_notin : b ∉ ({a} : Finset C) := by
    simp only [mem_singleton]
    exact ne_of_gt hab
  have h_win_b := h_eq_treat A 1 a b h_identical {a} h_win_a ha_in hb_notin
  have h_erase_union : ({a} : Finset C).erase a ∪ {b} = {b} := by simp
  rw [h_erase_union] at h_win_b
  have h_b_card : ({a} : Finset C).card = 1 := card_singleton a
  have h_le := h_win_b.2 {a} h_b_card
  have h_score_b : havoc_committee_score A {b} = 1 / 2 := by
    dsimp [havoc_committee_score, A]
    rw [sum_singleton]
    have h1 : b ∈ ({a, b} : Finset C) := mem_insert_of_mem (mem_singleton_self b)
    have h2 : ({a, b} : Finset C).filter (· < b) = {a} := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact (lt_irrefl _ hx).elim
      · rintro rfl
        exact ⟨Or.inl rfl, hab⟩
    have hcard : (({a, b} : Finset C).filter (· < b)).card = 1 := by rw [h2, card_singleton]
    change ({if b ∈ ({a, b} : Finset C) then (1 : ℚ) / ((({a, b} : Finset C).filter (· < b)).card + 1) else 0} : Multiset ℚ).sum = 1 / 2
    rw [Multiset.sum_singleton]
    simp [h1, hcard]
    norm_num
  rw [h_score_a, h_score_b] at h_le
  linarith
