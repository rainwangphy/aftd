import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinningSet
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_five_star_opposition

Topic: social_choice   Node: 8c6bd1501cd9

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2832, experiment 80418. Symmetry test for the five-candidate star truncation of state/campaigns/condorcet_four_tools/s2832/elect/README.md. Calibration and support checked in experiment 81938.

In a strict election with five candidates and equally many first-place votes for each, every four-set is a Condorcet winning set and exactly one fifth of the voters rank the outsider above all four.
-/

open Finset

theorem condorcet_five_star_opposition {n : ℕ} (P : Fin n → Equiv.Perm (Fin 5))
    (hn : 0 < n)
    (bal : ∀ a b : Fin 5, (univ.filter fun v => (P v).symm 0 = a).card =
      (univ.filter fun v => (P v).symm 0 = b).card)
    (S : Finset (Fin 5)) (hs : S.card = 4) :
    (∀ a, a ∉ S → 5 * (univ.filter fun v => ∀ b ∈ S, P v a < P v b).card = n) ∧
    is_condorcet_winning_set P S := by
  have count (a : Fin 5) (ha : a ∉ S) :
      5 * (univ.filter fun v => ∀ b ∈ S, P v a < P v b).card = n := by
    have se : S = univ.erase a := by
      apply eq_of_subset_of_card_le
      · intro b hb
        exact mem_erase.mpr ⟨fun h => ha (h ▸ hb), mem_univ _⟩
      · simp [card_erase_of_mem, hs]
    have row : (univ.filter fun v => ∀ b ∈ S, P v a < P v b) =
        (univ.filter fun v => (P v).symm 0 = a) := by
      ext v
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        by_contra hne
        have lt := h ((P v).symm 0) (se.symm ▸ mem_erase.mpr ⟨hne, mem_univ _⟩)
        rw [Equiv.apply_symm_apply] at lt
        exact (not_lt_of_ge (Fin.zero_le _)) lt
      · intro h b hb
        have e : P v a = 0 := by rw [← h, Equiv.apply_symm_apply]
        exact lt_of_le_of_ne (e.le.trans (Fin.zero_le _))
          (fun he => ha (((P v).injective he).symm ▸ hb))
    rw [row]
    have total := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin n))
      (univ : Finset (Fin 5)) (fun v => (P v).symm 0)
    have constCount := sum_const_nat (s := (univ : Finset (Fin 5))) (fun b _ => bal b a)
    rw [constCount] at total
    simpa using total
  refine ⟨count, ?_⟩
  intro a ha
  have := count a ha
  omega
