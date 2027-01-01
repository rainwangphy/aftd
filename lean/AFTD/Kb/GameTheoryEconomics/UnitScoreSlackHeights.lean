import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitBallotPrefixSlack
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable

/-!
# unit_score_slack_heights

Topic: social_choice   Node: 95ec80dc507a

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Natural prefix heights.

Every list d of tournament outdegrees admits nonnegative integer prefix heights H starting and ending at zero with d(i)−i equal to the increment at i.
-/

open Finset

theorem unit_score_slack_heights (n : ℕ) (d : Fin n → ℕ)
    (h : tournament_degree_vector_realizable n d) :
    ∃ H : ℕ → ℕ, H 0 = 0 ∧ H n = 0 ∧
      ∀ i : Fin n, d i + H i.val = i.val + H (i.val+1) := by
  obtain ⟨nonneg,total⟩ := unit_ballot_prefix_slack n d h
  let F (k : ℕ) := ∑ i : Fin n, if i.val < k then (d i : ℤ) - i.val else 0
  have z : F n = 0 := by simpa [F] using total
  refine ⟨fun k => (F k).toNat,by simp [F],by simp [z],fun i => ?_⟩
  have inc : F (i.val+1) = F i.val + ((d i : ℤ) - i.val) := by
    have step (j : Fin n) : (if j.val < i.val+1 then (d j : ℤ)-j.val else 0) =
        (if j.val < i.val then (d j : ℤ)-j.val else 0) +
        if j = i then (d i : ℤ)-i.val else 0 := by
      split_ifs <;> first | omega | (subst j; omega)
    simp only [F,step,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  have a : 0 ≤ F i.val := nonneg _
  have b : 0 ≤ F (i.val+1) := nonneg _
  change d i + (F i.val).toNat = i.val + (F (i.val+1)).toNat
  omega
