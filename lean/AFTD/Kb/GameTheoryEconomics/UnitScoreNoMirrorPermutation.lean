import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphOutCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# unit_score_no_mirror_permutation

Topic: social_choice   Node: 3a8ca6cde674

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Obstruction to extending unit_ballots_of_mirror_deviations by relabeling, experiments 99314 and 99315. This concerns an extra restriction on the construction.

The five threes followed by ten nines form a nondecreasing tournament outdegree sequence with strictly positive proper prefix slack above the sum of the zero-based indices. No permutation of these scores has its multiset of deviations from zero-based positions equal to its negation.
-/

private def mirrorScore (i : Fin 15) : ℕ := if i.val < 5 then 3 else 9

-- Each group of five is regular. The first group wins a matching against
-- the second, whose members each beat three members of the third.
private def mirrorWin (i j : Fin 15) : Bool :=
  if i.val / 5 = j.val / 5 then decide ((j.val + 19 - i.val) % 5 < 2)
  else if i.val < 5 then decide (j.val = i.val + 5)
  else if i.val < 10 then
    if j.val < 5 then decide (i.val ≠ j.val + 5)
    else decide ((j.val + 15 - i.val) % 5 < 3)
  else if j.val < 5 then true
  else decide (3 ≤ (i.val + 15 - j.val) % 5)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma mirrorTournament : tournament_degree_vector_realizable 15 mirrorScore := by
  let D : Digraph (Fin 15) := ⟨fun i j => mirrorWin i j = true⟩
  have diag : ∀ i, ¬ mirrorWin i i = true := by decide
  have opp : ∀ i j, i ≠ j → (mirrorWin i j = true ↔ ¬ mirrorWin j i = true) := by decide
  refine ⟨D, ⟨diag, opp⟩, ?_⟩
  have cnt : ∀ i, (Finset.univ.filter (fun j => mirrorWin i j = true)).card =
      mirrorScore i := by decide
  intro i
  unfold digraph_out_count
  convert cnt i using 2
  ext j
  simp [D]

theorem unit_score_no_mirror_permutation :
    ∃ d : Fin 15 → ℕ, d = (fun i => if i.val < 5 then 3 else 9) ∧
      Monotone d ∧ tournament_degree_vector_realizable 15 d ∧
      (∀ k : Fin 15, 0 < k.val →
        0 < ∑ i : Fin 15, if i.val < k.val then (d i : ℤ) - i.val else 0) ∧
      ¬ ∃ p : Equiv.Perm (Fin 15),
        Finset.univ.val.map (fun i : Fin 15 => (d (p i) : ℤ) - i.val) =
        Finset.univ.val.map (fun i : Fin 15 => (i.val : ℤ) - d (p i)) := by
  refine ⟨mirrorScore, rfl, ?_, mirrorTournament, by decide, ?_⟩
  · intro i j h
    unfold mirrorScore
    split_ifs <;> omega
  rintro ⟨p, h⟩
  have left (i : Fin 15) :
      ((mirrorScore (p i) : ℤ) - i.val) % 6 = (3 - (i.val : ℤ)) % 6 := by
    unfold mirrorScore
    split_ifs <;> omega
  have right (i : Fin 15) :
      ((i.val : ℤ) - mirrorScore (p i)) % 6 = ((i.val : ℤ) - 3) % 6 := by
    unfold mirrorScore
    split_ifs <;> omega
  have e := congrArg (Multiset.map (fun x : ℤ => x % 6)) h
  simp only [Multiset.map_map, Function.comp_def, left, right] at e
  have bad := congrArg (Multiset.count (1 : ℤ)) e
  exact (by decide : (Finset.univ.val.map (fun i : Fin 15 => (3 - (i.val : ℤ)) % 6)).count 1 ≠
    (Finset.univ.val.map (fun i : Fin 15 => ((i.val : ℤ) - 3) % 6)).count 1) bad
