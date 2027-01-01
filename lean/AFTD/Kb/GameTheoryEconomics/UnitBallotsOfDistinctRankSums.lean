import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.PermCardValLt
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# unit_ballots_of_distinct_rank_sums

Topic: social_choice   Node: 7430b068f3c1

Provenance: formalization of a published result. Source: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. The implication in Proposition 2 for individual lists, written with ranks starting at zero.

For nondecreasing natural scores d on Fin n, suppose d(i) plus i is the sum of two permutations of the zero-based ranks. There are three ballots with first ballot the identity, every pair split two to one, and Borda totals n−1+d(i).
-/

open Finset

theorem unit_ballots_of_distinct_rank_sums (n : ℕ) (d : Fin n → ℕ) (hd : Monotone d)
    (A B : Equiv.Perm (Fin n)) (s : ∀ i, (A i).val + (B i).val = d i + i.val) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n), P 0 = Equiv.refl _ ∧
      (∀ i j, i ≠ j → ∃ v, P v i < P v j) ∧
      ∀ i, borda_score 3 n P i = n - 1 + d i := by
  let Q : Fin 3 → Equiv.Perm (Fin n) := ![Fin.revPerm,A,B]
  let P (v) := (Q v).trans Fin.revPerm
  have zero : P 0 = Equiv.refl _ := by
    ext i
    change (Fin.rev (Fin.rev i)).val = i.val
    rw [Fin.rev_rev]
  refine ⟨P,zero,?_,?_⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨0,by rw [zero]; exact h⟩
    by_cases ai : A j < A i
    · exact ⟨1,Fin.rev_lt_rev.mpr ai⟩
    exact ⟨2,Fin.rev_lt_rev.mpr (show B j < B i by
      have := hd h.le
      have := s i
      have := s j
      omega)⟩
  · intro i
    have total : (∑ v, (Q v i).val) = n - 1 + d i := by
      rw [Fin.sum_univ_three]
      change (Fin.rev i).val + (A i).val + (B i).val = _
      rw [Fin.val_rev]
      have := s i
      omega
    unfold borda_score
    apply Eq.trans _ total
    apply sum_congr rfl
    intro v _
    have eq : (univ.filter fun j => P v i < P v j) =
        (univ.filter fun j => (Q v j).val < (Q v i).val) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, P, Equiv.trans_apply,
        Fin.revPerm_apply, Fin.rev_lt_rev]
      rfl
    rw [eq, perm_card_val_lt]
