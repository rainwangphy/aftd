import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaRankSumsOfMajorization
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.Tcs.TournamentCutCountSelfEqChooseTwo
import AFTD.Kb.Tcs.TournamentCutAddCutComplEqSumOutCount
import AFTD.Kb.GameTheoryEconomics.PermCardValLt
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.DigraphOutCount
import AFTD.Kb.Tcs.DigraphCutCount

/-!
# tournament_scores_three_exact_borda

Topic: social_choice   Node: 3a4cc475d05a

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Realize exact totals and all forced ballot disagreements by applying the full rank-sum theorem. No assertion about the majority winner of a specific pair.

For any tournament outdegree vector d on Fin n there are three linear ballots P with smaller rank preferred, on which the total number ranked below each i is n minus one plus d(i). For any distinct i,j with d(j) at most d(i) plus two, at least one ballot ranks i above j.
-/

open Finset

theorem tournament_scores_three_exact_borda (n : ℕ) (d : Fin n → ℕ)
    (h : tournament_degree_vector_realizable n d)
    :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → d y ≤ d x + 2 → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  classical
  obtain ⟨T, ht, hd⟩ := h
  let s (i : Fin n) := n - 1 + d i
  have count (A : Finset (Fin n)) :
      2 * (∑ i ∈ A, d i) = A.card * (A.card - 1) + 2 * digraph_cut_count T A Aᶜ := by
    have e := tournament_cut_add_cut_compl_eq_sum_out_count n T A
    rw [tournament_cut_count_self_eq_choose_two n T ht, Nat.choose_two_right,
      ← sum_range_id_mul_two] at e
    simp only [hd] at e
    rw [← sum_range_id_mul_two]
    omega
  have total : (∑ i, s i) = 3 * (∑ i : Fin n, i.val) := by
    have e := count univ
    simp [digraph_cut_count] at e
    have f : (∑ i : Fin n, i.val) * 2 = n * (n - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => k), sum_range_id_mul_two]
    simp only [s, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have lower (A : Finset (Fin n)) :
      3 * A.card * (A.card - 1) ≤ 2 * (∑ i ∈ A, s i) := by
    have size : A.card ≤ n := by simpa using card_le_univ A
    have le := Nat.mul_le_mul_left A.card (Nat.sub_le_sub_right size 1)
    have e := count A
    rw [mul_assoc]
    simp only [s, sum_add_distrib, sum_const, smul_eq_mul]
    omega
  obtain ⟨Q, weight⟩ := borda_rank_sums_of_majorization n 3 le_rfl s total lower
  let P := fun v => (Q v).trans Fin.revPerm
  refine ⟨P, ?_, ?_⟩
  · intro i j ne near
    by_contra! no
    have lt (v) : Q v i < Q v j := by
      have nd : ¬ Q v j < Q v i := fun h => (not_lt_of_ge (no v)) (Fin.rev_lt_rev.mpr h)
      exact lt_of_le_of_ne (le_of_not_gt nd) ((Q v).injective.ne ne)
    have diff : (∑ v, ((Q v i).val + 1)) ≤ ∑ v, (Q v j).val :=
      sum_le_sum (fun v _ => lt v)
    rw [sum_add_distrib, weight, weight] at diff
    simp only [s, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at diff
    omega
  intro i
  unfold borda_score
  apply Eq.trans _ (weight i)
  apply sum_congr rfl
  intro v _
  have eq : (univ.filter fun j => P v i < P v j) =
      (univ.filter fun j => (Q v j).val < (Q v i).val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, P, Equiv.trans_apply,
      Fin.revPerm_apply, Fin.rev_lt_rev]
    rfl
  rw [eq, perm_card_val_lt]
