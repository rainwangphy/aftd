import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NotNotCondorcetFourFoldGap5198
import AFTD.Kb.GameTheoryEconomics.CondorcetFourOppositionOfFoldGap
import AFTD.Kb.GameTheoryEconomics.CondorcetFourLocalGap

/-!
# condorcet_four_opposition_ge_twelve_twenty_fifths

Topic: social_choice   Node: 781a99f85a08

Provenance: helper lemma. OP-4157, IN-2582. Consequence of the refutation of not_condorcet_four_fold_gap_5198. Related bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133 .

There is a finite election with at least one voter such that for each committee of at most four candidates, some outsider is ranked above every member by at least 12/25 of the voters.
-/

open Finset
set_option maxHeartbeats 1500000

theorem condorcet_four_opposition_ge_twelve_twenty_fifths :
    ∃ (n m : ℕ) (P : Fin n → Equiv.Perm (Fin m)), 0 < n ∧
      ∀ S : Finset (Fin m), S.card ≤ 4 → ∃ a, a ∉ S ∧
        12 * n ≤ 25 * (Finset.univ.filter fun v => ∀ b ∈ S, P v a < P v b).card := by
  classical
  have pos : condorcet_four_local_gap 5198 :=
    Classical.byContradiction not_not_condorcet_four_fold_gap_5198
  obtain ⟨n,m,P,hn,cover⟩ := condorcet_four_opposition_of_fold_gap (by decide : 5198 < 9998) pos
  refine ⟨n,m,P,hn,fun S hs => ?_⟩
  obtain ⟨a,ha,h⟩ := cover S hs
  exact ⟨a,ha,by omega⟩
