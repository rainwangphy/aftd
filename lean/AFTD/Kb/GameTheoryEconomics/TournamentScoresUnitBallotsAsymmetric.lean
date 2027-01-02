import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TournamentScoresUnitBallotsFerrers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# tournament_scores_unit_ballots_asymmetric

Topic: social_choice   Node: fad61cdfcf9c

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Example applying the general Ferrers theorem, with endpoint deviations k and 1−k. AFTD experiments 101242 and 101246.

Let k≥4 and t≥0 be natural. Take d on Fin (k+2+t+k) equal at every position i to asymmetric k t i, namely k for the first k+2 positions, then k+2 through k+1+t, then k+1+t repeated k−1 times and a final k+2+t. There are three permutation ballots splitting every comparison and giving each candidate i Borda score k+2+t+k−1+d(i).
-/

open UnitFerrers

namespace UnitFerrers

def asymmetric (k t i : ℕ) :=
  if i < k+2 then k else if i < k+2+t then i else
    if i+1 < k+2+t+k then k+1+t else k+2+t

end UnitFerrers

theorem tournament_scores_unit_ballots_asymmetric (k t : ℕ) (hk : 4 ≤ k)
    (d : Fin (k+2+t+k) → ℕ) (hd : ∀ i, d i = asymmetric k t i.val) :
    ∃ P : Fin 3 → Equiv.Perm (Fin (k+2+t+k)),
      (∀ i j, i ≠ j → ∃ v, P v i < P v j) ∧
      ∀ i, borda_score 3 (k+2+t+k) P i = k+2+t+k-1+d i := by
  let L (i : Fin (k+2+t)) := if i.val+1 < k then k-i.val else 0
  let R (j : Fin k) := min (k-1) (k-j.val)
  let H (x : ℕ) := if x=k ∨ x=k+1 then 1 else 0
  refine tournament_scores_unit_ballots_ferrers (k+2+t) k d ?_ L R ?_ ?_ ?_ ?_ ?_ H
    (fun _ => 0) ?_ ?_ ?_ ?_
  · intro i j le
    rw [hd,hd]
    unfold asymmetric
    split_ifs <;> omega
  · intro i j le; unfold L; split_ifs <;> omega
  · intro i j le; unfold R; omega
  · intro i; unfold L; split <;> omega
  · intro j; unfold R; omega
  · intro i j; unfold L R; split <;> omega
  · refine ⟨by unfold H; split <;> omega,by unfold H; split <;> omega,?_⟩
    intro l u h _ _ _ _ _
    left
    unfold H
    split <;> omega
  · exact ⟨rfl,rfl,fun _ _ _ _ _ _ _ _ => .inl (Nat.zero_le _)⟩
  · intro i
    rw [hd,Fin.val_castAdd]
    unfold asymmetric L H
    split_ifs <;> omega
  · intro j
    rw [hd,Fin.val_natAdd,Fin.val_rev]
    unfold asymmetric R
    split_ifs <;> omega
