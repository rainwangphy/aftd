import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSevenCoreThresholdGap
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixChecksThrough78
import AFTD.Kb.Tcs.PinwheelSixTeamUnknownPivotPrefixExcludesFailure
import AFTD.Kb.Tcs.PinwheelSixTeamUnknownPivotChecksAllLargeMinima
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixVerificationSuffices
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.PinwheelSixTeamCompletedPrefixChecks

/-!
# pinwheel_six_noncore_failed_folds_have_schedulable_proper_subfamily

Topic: algorithms   Node: 420bf4d508d5

Provenance: helper lemma. AFTD structural reduction for OP-2742 in the six-period case of Conjecture 8.1, arXiv:2612.00099. Experiments 48855, 48858 and 48860.

For six strictly increasing periods at least two, with each team nonempty and smaller than its period, suppose density reaches 30221/24480, the leading teams are not the (3,1),(5,3) core, and every nonempty proper subfamily and every rounded whole-team fold falls strictly below its conjectured threshold for its actual number of distinct periods. Then one of the six teams can be omitted entirely and the other five teams admit a covering schedule at their original periods.
-/

section
set_option Elab.async false
namespace PinwheelFastEarly2742
open SixTree2742
theorem piece0 (blocks : pinwheel_six_team_completed_prefix_checks 8) : SixPrefixVerification2742.checks 0 := SixPrefixVerification2742.extract 8 0 blocks (by decide)
theorem piece1 (blocks : pinwheel_six_team_completed_prefix_checks 8) : SixPrefixVerification2742.checks 1 := SixPrefixVerification2742.extract 8 1 blocks (by decide)
theorem piece2 (blocks : pinwheel_six_team_completed_prefix_checks 8) : SixPrefixVerification2742.checks 2 := SixPrefixVerification2742.extract 8 2 blocks (by decide)
theorem piece3 (blocks : pinwheel_six_team_completed_prefix_checks 8) : SixPrefixVerification2742.checks 3 := SixPrefixVerification2742.extract 8 3 blocks (by decide)
theorem piece4 (blocks : pinwheel_six_team_completed_prefix_checks 8) : SixPrefixVerification2742.checks 4 := SixPrefixVerification2742.extract 8 4 blocks (by decide)
theorem piece5 (blocks : pinwheel_six_team_completed_prefix_checks 8) : SixPrefixVerification2742.checks 5 := SixPrefixVerification2742.extract 8 5 blocks (by decide)
theorem piece6 (blocks : pinwheel_six_team_completed_prefix_checks 8) : SixPrefixVerification2742.checks 6 := SixPrefixVerification2742.extract 8 6 blocks (by decide)
theorem piece7 (blocks : pinwheel_six_team_completed_prefix_checks 8) : SixPrefixVerification2742.checks 7 := SixPrefixVerification2742.extract 8 7 blocks (by decide)
theorem full2 (blocks : pinwheel_six_team_completed_prefix_checks 8) : root 2=true := by
  apply combine_root 2 _ (piece0 blocks).2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 2 at hk
    match k with
    | 0 => exact (piece0 blocks).1
    | 1 => exact (piece0 blocks).2.1
    | k+2 => omega
theorem full3 (blocks : pinwheel_six_team_completed_prefix_checks 8) : root 3=true := by
  apply combine_root 3 _ (piece1 blocks).2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 5 at hk
    match k with
    | 0 => exact (piece0 blocks).2.2.2
    | 1 => exact (piece1 blocks).1
    | 2 => exact (piece1 blocks).2.1
    | 3 => exact (piece1 blocks).2.2.1
    | 4 => exact (piece1 blocks).2.2.2.1
    | k+5 => omega
theorem full4 (blocks : pinwheel_six_team_completed_prefix_checks 8) : root 4=true := by
  apply combine_root 4 _ (piece4 blocks).2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 7 at hk
    match k with
    | 0 => exact (piece2 blocks)
    | 1 => exact (piece3 blocks)
    | 2 => exact (piece4 blocks).1
    | 3 => exact (piece4 blocks).2.1
    | 4 => exact (piece4 blocks).2.2.1
    | 5 => exact (piece4 blocks).2.2.2.1
    | 6 => exact (piece4 blocks).2.2.2.2.1
    | k+7 => omega
theorem full5 (blocks : pinwheel_six_team_completed_prefix_checks 8) : root 5=true := by
  apply combine_root 5 _ (piece5 blocks).2.2.2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 9 at hk
    match k with
    | 0 => exact (piece5 blocks).1
    | 1 => exact (piece5 blocks).2.1
    | 2 => exact (piece5 blocks).2.2.1
    | 3 => exact (piece5 blocks).2.2.2.1
    | 4 => exact (piece5 blocks).2.2.2.2.1
    | 5 => exact (piece5 blocks).2.2.2.2.2.1
    | 6 => exact (piece5 blocks).2.2.2.2.2.2.1
    | 7 => exact (piece5 blocks).2.2.2.2.2.2.2.1
    | 8 => exact (piece5 blocks).2.2.2.2.2.2.2.2.1
    | k+9 => omega
theorem full6 (blocks : pinwheel_six_team_completed_prefix_checks 8) : root 6=true := by
  apply combine_root 6 _ (piece6 blocks).2.2.2.2.2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 10 at hk
    match k with
    | 0 => exact (piece5 blocks).2.2.2.2.2.2.2.2.2.2
    | 1 => exact (piece6 blocks).1
    | 2 => exact (piece6 blocks).2.1
    | 3 => exact (piece6 blocks).2.2.1
    | 4 => exact (piece6 blocks).2.2.2.1
    | 5 => exact (piece6 blocks).2.2.2.2.1
    | 6 => exact (piece6 blocks).2.2.2.2.2.1
    | 7 => exact (piece6 blocks).2.2.2.2.2.2.1
    | 8 => exact (piece6 blocks).2.2.2.2.2.2.2.1
    | 9 => exact (piece6 blocks).2.2.2.2.2.2.2.2.1
    | k+10 => omega

theorem early (blocks : pinwheel_six_team_completed_prefix_checks 8) (p : ℕ) (lo : 2 ≤ p) (hi : p < 7) :
    SixTree2742.root p=true := by
  interval_cases p
  · exact full2 blocks
  · exact full3 blocks
  · exact full4 blocks
  · exact full5 blocks
  · exact full6 blocks
end PinwheelFastEarly2742
namespace PinwheelFuture2742
open SixTree2742
theorem finish {p x : I→ℕ} (F : Hyp p x) (ready : pinwheel_six_team_completed_prefix_checks 8)
    (large : ∀z,7 ≤ z → z < 45 → start z=true) : CanDrop p x := by
  by_cases high : 7 ≤ p 0
  · exact (excluded F (large _ high (first_small F))).elim
  by_contra bad
  have no:=nodrop_walk F bad 5 1 (by decide) (by decide)
  have rr:=PinwheelFastEarly2742.early ready _ (F.two 0) (by omega)
  have hx:=F.pos 0
  have jlt : x 0-1 < p 0-1 := by omega
  have chk:=List.all_eq_true.mp rr _ (List.mem_range.mpr jlt)
  rw [show x 0-1+1=x 0 by omega] at chk
  exact no chk
end PinwheelFuture2742
end

theorem pinwheel_six_noncore_failed_folds_have_schedulable_proper_subfamily (a x : Fin 6 → ℕ) (ha : StrictMono a)
    (hp : ∀ i, 2 ≤ a i) (hx : ∀ i, 0 < x i ∧ x i < a i)
    (target : (30221 : ℝ)/24480 ≤ ∑ i, (x i : ℝ)/a i)
    (noncore : ¬ (a 0=3 ∧ x 0=1 ∧ a 1=5 ∧ x 1=3))
    (proper : ∀ s : Finset (Fin 6), s.Nonempty → s≠Finset.univ →
      (∑ j∈s, (x j : ℝ)/a j) < PinwheelGap.C s.card)
    (failed : ∀ i : Fin 6,
      let s := Finset.univ.erase i
      let q := fun j => pinwheel_team_fold_period (a i) (x i) (a j)
      (∑ j∈s, (x j : ℝ)/q j) < PinwheelGap.C (s.image q).card) :
    ∃ (i : Fin 6) (f : ℕ → (Σ j : {j : Fin 6 // j≠i}, Fin (x j.val))),
      ∀ t u, t<u → f t=f u → a (f t).1.val ≤ u-t := by
  exact PinwheelFuture2742.finish ⟨ha,hp,hx,target,noncore,proper,failed⟩ pinwheel_six_team_prefix_checks_through_7_8 pinwheel_six_team_unknown_pivot_checks_all_large_minima
