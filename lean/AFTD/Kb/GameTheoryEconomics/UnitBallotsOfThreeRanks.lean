import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitBallotDecomposeRankCounts
import AFTD.Kb.GameTheoryEconomics.PermCardValLt
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# unit_ballots_of_three_ranks

Topic: social_choice   Node: d4431fd074dc

Provenance: helper lemma. OP-3476, Section 10, Conjecture 1 of arXiv:2612.15764, https://arxiv.org/pdf/2612.15764#page=17. This is a helper for a construction by assigning one low slot and a pair of other slots to each candidate, counting opponents ranked below.

Suppose each candidate i has three ranks t(i), a(i), b(i) in Fin n with t(i) a minimum, sum n minus one plus d(i), and each rank used exactly three times across all candidates. Whenever one score exceeds another by at least three, the higher scorer has a weakly smaller minimum rank. Then three ballots realize n minus one plus d(i) opponents ranked below i in total and each distinct pair has supporters on both sides.
-/

open Finset in
theorem unit_ballots_of_three_ranks (n : ℕ) (d : Fin n → ℕ)
    (t a b : Fin n → Fin n) (low : ∀ i, t i ≤ a i ∧ t i ≤ b i)
    (ord : ∀ i j, d i + 3 ≤ d j → t j ≤ t i)
    (total : ∀ i, (t i).val + (a i).val + (b i).val = n-1+d i)
    (cnt : ∀ j, ∑ i, ((if t i = j then 1 else 0) +
      (if a i = j then 1 else 0) + (if b i = j then 1 else 0)) = 3) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  let A (i j : Fin n) := (if t i = j then 1 else 0) +
      (if a i = j then 1 else 0) + (if b i = j then 1 else 0)
  have r (i) : ∑ j, A i j = 3 := by
    simp [A,sum_add_distrib]
  obtain ⟨Q,c⟩ := unit_ballot_decompose_rank_counts n 3 A r cnt
  have weight (i) : ∑ v, (Q v i).val = n-1+d i := by
    calc
      _ = ∑ v, ∑ j : Fin n, (if Q v i = j then 1 else 0) * j.val := by simp
      _ = ∑ j : Fin n, A i j * j.val := by
        rw [sum_comm]; simp_rw [← sum_mul,c]
      _ = _ := by simp [A,add_mul,sum_add_distrib,total]
  have lower (v : Fin 3) (i : Fin n) : t i ≤ Q v i := by
    by_contra! bad
    have x := single_le_sum (s:=univ) (f:=fun w => if Q w i = Q v i then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ v)
    have u : a i ≠ Q v i := ne_of_gt (bad.trans_le (low i).1)
    have w : b i ≠ Q v i := ne_of_gt (bad.trans_le (low i).2)
    rw [c] at x
    simp [A,u,w,bad.ne'] at x
  have hit (i : Fin n) : ∃ v, Q v i = t i := by
    by_contra! no
    have x := c i (t i)
    simp [A,no] at x
    omega
  let P := fun v => (Q v).trans Fin.revPerm
  refine ⟨P,?_,?_⟩
  · intro i j ne
    by_contra! no
    have lt (v) : Q v i < Q v j := by
      have nd : ¬ Q v j < Q v i := fun h => (not_lt_of_ge (no v)) (Fin.rev_lt_rev.mpr h)
      exact lt_of_le_of_ne (le_of_not_gt nd) ((Q v).injective.ne ne)
    have step : ∑ v, ((Q v i).val + 1) ≤ ∑ v, (Q v j).val :=
      sum_le_sum (fun v _ => lt v)
    rw [sum_add_distrib,weight,weight] at step
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at step
    obtain ⟨v,hv⟩ := hit j
    have u := lt v
    rw [hv] at u
    exact (not_lt_of_ge (ord i j (by omega))) ((lower v i).trans_lt u)
  intro i
  unfold borda_score
  apply Eq.trans _ (weight i)
  apply sum_congr rfl
  intro v _
  have eq : (univ.filter fun j => P v i < P v j) =
      (univ.filter fun j => (Q v j).val < (Q v i).val) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,P,Equiv.trans_apply,Fin.revPerm_apply,Fin.rev_lt_rev]
    rfl
  rw [eq,perm_card_val_lt]
