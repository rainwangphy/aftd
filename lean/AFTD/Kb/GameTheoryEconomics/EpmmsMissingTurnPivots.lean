import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitUpgradePivot
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnEssential
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnOrdered
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoVoterCrossComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction

/-!
# epmms_missing_turn_pivots

Topic: fair_division   Node: b6dcc749c867

Provenance: helper lemma. OP-3130, IN-2742. Step in the paired turn route in state/campaigns/exact_epmms_all_additive_goods.md. AFTD experiments 79306–79456. Compare arXiv:2612.06515 Section 6 on pairwise acceptance and arXiv:2612.28336 on the four-agent case.

If both voters miss the turn, they still do so at an ordered essential pair with this extra property for each voter. Every strict increase obtainable in X by a price swap with Y turns some rejected removable bundle outside Y into an approved one, with a specified supporting partition.
-/

set_option maxHeartbeats 2500000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering
open E3130.Joint

theorem epmms_missing_turn_pivots {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (ab : E3130.Obstacle.prices u a b X Y) (ba : E3130.Obstacle.prices u b a X Y)
    (mx : mutualAt u a b X) (my : mutualAt u a b Y)
    (ma : missing (u a) X) (mb : missing (u b) X) :
    ∃ (v : Fin 4 → Fin m → ℝ) (U V : Goods m), (∀ k j, 0 ≤ v k j) ∧ sortedIn v U V ∧
      togetherOrder v a b U V ∧ trapped v a U V ∧ trapped v b U V ∧
      E3130.Obstacle.prices v a b U V ∧ E3130.Obstacle.prices v b a U V ∧
      mutualAt v a b U ∧ mutualAt v a b V ∧ missing (v a) U ∧ missing (v b) U ∧
      essential v a b U V ∧ essential v b a U V ∧
      pivots v a b U V ∧ pivots v b a U V := by
  obtain ⟨v,U,V,nn,r,l,k,s,t,peak,high⟩ :=
    selectPeak hu e (beginTest hu e ta tb ab ba mx my) ma mb
  have y := (l.less r nn e).le
  have z := (k.less r.swap nn (swapIndex e)).le
  have sw : togetherOrder v b a U V := fun g ng j hj => (t g ng j hj).imp And.symm And.symm
  exact ⟨v,U,V,nn,s,t,r.trap nn e y z,r.swap.trap nn (swapIndex e) z y,
    r.price nn e y z,r.swap.price nn (swapIndex e) z y,r.mx,r.my,l,k,
    essential_of_max nn e r l k t peak,essential_of_max nn (swapIndex e) r.swap k l sw peak.swap,
    pivot_of_peak nn e r l k high,pivot_of_peak nn (swapIndex e) r.swap k l high.swap⟩
