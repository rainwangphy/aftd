import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamCompletedPrefixChecks
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck

/-!
# pinwheel_six_team_complete_blocks_imply_prefix_checks

Topic: algorithms   Node: 83dbf7df845a

Provenance: helper lemma. Finite proof reduction for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 48951 and 49041.

Completion of all fifty certificate blocks supplies the full prefix check for every first period from two to forty-four, by assembling all band and multiplicity ranges.
-/

set_option Elab.async false
namespace SixTree2742
theorem piece0 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 0 := SixPrefixVerification2742.extract 50 0 blocks (by decide)
theorem piece1 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 1 := SixPrefixVerification2742.extract 50 1 blocks (by decide)
theorem piece2 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 2 := SixPrefixVerification2742.extract 50 2 blocks (by decide)
theorem piece3 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 3 := SixPrefixVerification2742.extract 50 3 blocks (by decide)
theorem piece4 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 4 := SixPrefixVerification2742.extract 50 4 blocks (by decide)
theorem piece5 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 5 := SixPrefixVerification2742.extract 50 5 blocks (by decide)
theorem piece6 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 6 := SixPrefixVerification2742.extract 50 6 blocks (by decide)
theorem piece7 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 7 := SixPrefixVerification2742.extract 50 7 blocks (by decide)
theorem piece8 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 8 := SixPrefixVerification2742.extract 50 8 blocks (by decide)
theorem piece9 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 9 := SixPrefixVerification2742.extract 50 9 blocks (by decide)
theorem piece10 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 10 := SixPrefixVerification2742.extract 50 10 blocks (by decide)
theorem piece11 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 11 := SixPrefixVerification2742.extract 50 11 blocks (by decide)
theorem piece12 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 12 := SixPrefixVerification2742.extract 50 12 blocks (by decide)
theorem piece13 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 13 := SixPrefixVerification2742.extract 50 13 blocks (by decide)
theorem piece14 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 14 := SixPrefixVerification2742.extract 50 14 blocks (by decide)
theorem piece15 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 15 := SixPrefixVerification2742.extract 50 15 blocks (by decide)
theorem piece16 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 16 := SixPrefixVerification2742.extract 50 16 blocks (by decide)
theorem piece17 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 17 := SixPrefixVerification2742.extract 50 17 blocks (by decide)
theorem piece18 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 18 := SixPrefixVerification2742.extract 50 18 blocks (by decide)
theorem piece19 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 19 := SixPrefixVerification2742.extract 50 19 blocks (by decide)
theorem piece20 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 20 := SixPrefixVerification2742.extract 50 20 blocks (by decide)
theorem piece21 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 21 := SixPrefixVerification2742.extract 50 21 blocks (by decide)
theorem piece22 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 22 := SixPrefixVerification2742.extract 50 22 blocks (by decide)
theorem piece23 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 23 := SixPrefixVerification2742.extract 50 23 blocks (by decide)
theorem piece24 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 24 := SixPrefixVerification2742.extract 50 24 blocks (by decide)
theorem piece25 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 25 := SixPrefixVerification2742.extract 50 25 blocks (by decide)
theorem piece26 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 26 := SixPrefixVerification2742.extract 50 26 blocks (by decide)
theorem piece27 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 27 := SixPrefixVerification2742.extract 50 27 blocks (by decide)
theorem piece28 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 28 := SixPrefixVerification2742.extract 50 28 blocks (by decide)
theorem piece29 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 29 := SixPrefixVerification2742.extract 50 29 blocks (by decide)
theorem piece30 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 30 := SixPrefixVerification2742.extract 50 30 blocks (by decide)
theorem piece31 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 31 := SixPrefixVerification2742.extract 50 31 blocks (by decide)
theorem piece32 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 32 := SixPrefixVerification2742.extract 50 32 blocks (by decide)
theorem piece33 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 33 := SixPrefixVerification2742.extract 50 33 blocks (by decide)
theorem piece34 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 34 := SixPrefixVerification2742.extract 50 34 blocks (by decide)
theorem piece35 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 35 := SixPrefixVerification2742.extract 50 35 blocks (by decide)
theorem piece36 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 36 := SixPrefixVerification2742.extract 50 36 blocks (by decide)
theorem piece37 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 37 := SixPrefixVerification2742.extract 50 37 blocks (by decide)
theorem piece38 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 38 := SixPrefixVerification2742.extract 50 38 blocks (by decide)
theorem piece39 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 39 := SixPrefixVerification2742.extract 50 39 blocks (by decide)
theorem piece40 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 40 := SixPrefixVerification2742.extract 50 40 blocks (by decide)
theorem piece41 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 41 := SixPrefixVerification2742.extract 50 41 blocks (by decide)
theorem piece42 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 42 := SixPrefixVerification2742.extract 50 42 blocks (by decide)
theorem piece43 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 43 := SixPrefixVerification2742.extract 50 43 blocks (by decide)
theorem piece44 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 44 := SixPrefixVerification2742.extract 50 44 blocks (by decide)
theorem piece45 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 45 := SixPrefixVerification2742.extract 50 45 blocks (by decide)
theorem piece46 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 46 := SixPrefixVerification2742.extract 50 46 blocks (by decide)
theorem piece47 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 47 := SixPrefixVerification2742.extract 50 47 blocks (by decide)
theorem piece48 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 48 := SixPrefixVerification2742.extract 50 48 blocks (by decide)
theorem piece49 (blocks : pinwheel_six_team_completed_prefix_checks 50) : SixPrefixVerification2742.checks 49 := SixPrefixVerification2742.extract 50 49 blocks (by decide)
theorem full2 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 2=true := by
  apply combine_root 2 _ (piece0 blocks).2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 2 at hk
    match k with
    | 0 => exact (piece0 blocks).1
    | 1 => exact (piece0 blocks).2.1
    | k+2 => omega
theorem full3 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 3=true := by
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
theorem full4 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 4=true := by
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
theorem full5 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 5=true := by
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
theorem full6 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 6=true := by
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
theorem full7 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 7=true := by
  apply combine_root 7 _ (piece9 blocks).2.2.2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 11 at hk
    match k with
    | 0 => exact (piece7 blocks)
    | 1 => exact (piece8 blocks).1
    | 2 => exact (piece8 blocks).2.1
    | 3 => exact (piece8 blocks).2.2
    | 4 => exact (piece9 blocks).1
    | 5 => exact (piece9 blocks).2.1
    | 6 => exact (piece9 blocks).2.2.1
    | 7 => exact (piece9 blocks).2.2.2.1
    | 8 => exact (piece9 blocks).2.2.2.2.1
    | 9 => exact (piece9 blocks).2.2.2.2.2.1
    | 10 => exact (piece9 blocks).2.2.2.2.2.2.1
    | k+11 => omega
theorem full8 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 8=true := by
  apply combine_root 8 _ (piece12 blocks).2.2.2.2.2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 11 at hk
    match k with
    | 0 => exact (piece10 blocks)
    | 1 => exact (piece11 blocks)
    | 2 => exact (piece12 blocks).1
    | 3 => exact (piece12 blocks).2.1
    | 4 => exact (piece12 blocks).2.2.1
    | 5 => exact (piece12 blocks).2.2.2.1
    | 6 => exact (piece12 blocks).2.2.2.2.1
    | 7 => exact (piece12 blocks).2.2.2.2.2.1
    | 8 => exact (piece12 blocks).2.2.2.2.2.2.1
    | 9 => exact (piece12 blocks).2.2.2.2.2.2.2.1
    | 10 => exact (piece12 blocks).2.2.2.2.2.2.2.2.1
    | k+11 => omega
theorem full9 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 9=true := by
  apply combine_root 9 _ (piece16 blocks).2.2.2.2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 12 at hk
    match k with
    | 0 => exact (piece13 blocks)
    | 1 => exact (piece14 blocks)
    | 2 => exact (piece15 blocks).1
    | 3 => exact (piece15 blocks).2
    | 4 => exact (piece16 blocks).1
    | 5 => exact (piece16 blocks).2.1
    | 6 => exact (piece16 blocks).2.2.1
    | 7 => exact (piece16 blocks).2.2.2.1
    | 8 => exact (piece16 blocks).2.2.2.2.1
    | 9 => exact (piece16 blocks).2.2.2.2.2.1
    | 10 => exact (piece16 blocks).2.2.2.2.2.2.1
    | 11 => exact (piece16 blocks).2.2.2.2.2.2.2.1
    | k+12 => omega
theorem full10 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 10=true := by
  apply combine_root 10 _ (piece20 blocks).2.2.2.2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 12 at hk
    match k with
    | 0 => exact (piece17 blocks)
    | 1 => exact (piece18 blocks)
    | 2 => exact (piece19 blocks).1
    | 3 => exact (piece19 blocks).2
    | 4 => exact (piece20 blocks).1
    | 5 => exact (piece20 blocks).2.1
    | 6 => exact (piece20 blocks).2.2.1
    | 7 => exact (piece20 blocks).2.2.2.1
    | 8 => exact (piece20 blocks).2.2.2.2.1
    | 9 => exact (piece20 blocks).2.2.2.2.2.1
    | 10 => exact (piece20 blocks).2.2.2.2.2.2.1
    | 11 => exact (piece20 blocks).2.2.2.2.2.2.2.1
    | k+12 => omega
theorem full11 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 11=true := by
  apply combine_root 11 _ (piece25 blocks).2.2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 12 at hk
    match k with
    | 0 => exact (piece21 blocks)
    | 1 => exact (piece22 blocks)
    | 2 => exact (piece23 blocks)
    | 3 => exact (piece24 blocks).1
    | 4 => exact (piece24 blocks).2.1
    | 5 => exact (piece24 blocks).2.2
    | 6 => exact (piece25 blocks).1
    | 7 => exact (piece25 blocks).2.1
    | 8 => exact (piece25 blocks).2.2.1
    | 9 => exact (piece25 blocks).2.2.2.1
    | 10 => exact (piece25 blocks).2.2.2.2.1
    | 11 => exact (piece25 blocks).2.2.2.2.2.1
    | k+12 => omega
theorem full12 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 12=true := by
  apply combine_root 12 _ (piece29 blocks).2.2.2.2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 12 at hk
    match k with
    | 0 => exact (piece26 blocks)
    | 1 => exact (piece27 blocks)
    | 2 => exact (piece28 blocks).1
    | 3 => exact (piece28 blocks).2
    | 4 => exact (piece29 blocks).1
    | 5 => exact (piece29 blocks).2.1
    | 6 => exact (piece29 blocks).2.2.1
    | 7 => exact (piece29 blocks).2.2.2.1
    | 8 => exact (piece29 blocks).2.2.2.2.1
    | 9 => exact (piece29 blocks).2.2.2.2.2.1
    | 10 => exact (piece29 blocks).2.2.2.2.2.2.1
    | 11 => exact (piece29 blocks).2.2.2.2.2.2.2.1
    | k+12 => omega
theorem full13 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 13=true := by
  apply combine_root 13 _ (piece33 blocks).2.2.2.2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 12 at hk
    match k with
    | 0 => exact (piece30 blocks)
    | 1 => exact (piece31 blocks)
    | 2 => exact (piece32 blocks).1
    | 3 => exact (piece32 blocks).2
    | 4 => exact (piece33 blocks).1
    | 5 => exact (piece33 blocks).2.1
    | 6 => exact (piece33 blocks).2.2.1
    | 7 => exact (piece33 blocks).2.2.2.1
    | 8 => exact (piece33 blocks).2.2.2.2.1
    | 9 => exact (piece33 blocks).2.2.2.2.2.1
    | 10 => exact (piece33 blocks).2.2.2.2.2.2.1
    | 11 => exact (piece33 blocks).2.2.2.2.2.2.2.1
    | k+12 => omega
theorem full14 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 14=true := by
  apply combine_root 14 _ (piece37 blocks).2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 12 at hk
    match k with
    | 0 => exact (piece34 blocks)
    | 1 => exact (piece35 blocks)
    | 2 => exact (piece36 blocks).1
    | 3 => exact (piece36 blocks).2.1
    | 4 => exact (piece36 blocks).2.2
    | 5 => exact (piece37 blocks).1
    | 6 => exact (piece37 blocks).2.1
    | 7 => exact (piece37 blocks).2.2.1
    | 8 => exact (piece37 blocks).2.2.2.1
    | 9 => exact (piece37 blocks).2.2.2.2.1
    | 10 => exact (piece37 blocks).2.2.2.2.2.1
    | 11 => exact (piece37 blocks).2.2.2.2.2.2.1
    | k+12 => omega
theorem full15 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 15=true := by
  apply combine_root 15 _ (piece39 blocks).2.2.2.2.2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 12 at hk
    match k with
    | 0 => exact (piece37 blocks).2.2.2.2.2.2.2.2
    | 1 => exact (piece38 blocks).1
    | 2 => exact (piece38 blocks).2
    | 3 => exact (piece39 blocks).1
    | 4 => exact (piece39 blocks).2.1
    | 5 => exact (piece39 blocks).2.2.1
    | 6 => exact (piece39 blocks).2.2.2.1
    | 7 => exact (piece39 blocks).2.2.2.2.1
    | 8 => exact (piece39 blocks).2.2.2.2.2.1
    | 9 => exact (piece39 blocks).2.2.2.2.2.2.1
    | 10 => exact (piece39 blocks).2.2.2.2.2.2.2.1
    | 11 => exact (piece39 blocks).2.2.2.2.2.2.2.2.1
    | k+12 => omega
theorem full16 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 16=true := by
  apply combine_root 16 _ (piece41 blocks).2.2.2.2.2.2.2.2.2
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 11 at hk
    match k with
    | 0 => exact (piece40 blocks).1
    | 1 => exact (piece40 blocks).2
    | 2 => exact (piece41 blocks).1
    | 3 => exact (piece41 blocks).2.1
    | 4 => exact (piece41 blocks).2.2.1
    | 5 => exact (piece41 blocks).2.2.2.1
    | 6 => exact (piece41 blocks).2.2.2.2.1
    | 7 => exact (piece41 blocks).2.2.2.2.2.1
    | 8 => exact (piece41 blocks).2.2.2.2.2.2.1
    | 9 => exact (piece41 blocks).2.2.2.2.2.2.2.1
    | 10 => exact (piece41 blocks).2.2.2.2.2.2.2.2.1
    | k+11 => omega
theorem full17 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 17=true := by
  apply combine_root 17 _ (piece43 blocks).2.2.2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 11 at hk
    match k with
    | 0 => exact (piece42 blocks).1
    | 1 => exact (piece42 blocks).2
    | 2 => exact (piece43 blocks).1
    | 3 => exact (piece43 blocks).2.1
    | 4 => exact (piece43 blocks).2.2.1
    | 5 => exact (piece43 blocks).2.2.2.1
    | 6 => exact (piece43 blocks).2.2.2.2.1
    | 7 => exact (piece43 blocks).2.2.2.2.2.1
    | 8 => exact (piece43 blocks).2.2.2.2.2.2.1
    | 9 => exact (piece43 blocks).2.2.2.2.2.2.2.1
    | 10 => exact (piece43 blocks).2.2.2.2.2.2.2.2.1
    | k+11 => omega
theorem full18 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 18=true := by
  apply combine_root 18 _ (piece44 blocks).2.2.2.2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 11 at hk
    match k with
    | 0 => exact (piece43 blocks).2.2.2.2.2.2.2.2.2.2
    | 1 => exact (piece44 blocks).1
    | 2 => exact (piece44 blocks).2.1
    | 3 => exact (piece44 blocks).2.2.1
    | 4 => exact (piece44 blocks).2.2.2.1
    | 5 => exact (piece44 blocks).2.2.2.2.1
    | 6 => exact (piece44 blocks).2.2.2.2.2.1
    | 7 => exact (piece44 blocks).2.2.2.2.2.2.1
    | 8 => exact (piece44 blocks).2.2.2.2.2.2.2.1
    | 9 => exact (piece44 blocks).2.2.2.2.2.2.2.2.1
    | 10 => exact (piece44 blocks).2.2.2.2.2.2.2.2.2.1
    | k+11 => omega
theorem full19 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 19=true := by
  apply combine_root 19 _ (piece45 blocks).2.2.2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 10 at hk
    match k with
    | 0 => exact (piece44 blocks).2.2.2.2.2.2.2.2.2.2.2
    | 1 => exact (piece45 blocks).1
    | 2 => exact (piece45 blocks).2.1
    | 3 => exact (piece45 blocks).2.2.1
    | 4 => exact (piece45 blocks).2.2.2.1
    | 5 => exact (piece45 blocks).2.2.2.2.1
    | 6 => exact (piece45 blocks).2.2.2.2.2.1
    | 7 => exact (piece45 blocks).2.2.2.2.2.2.1
    | 8 => exact (piece45 blocks).2.2.2.2.2.2.2.1
    | 9 => exact (piece45 blocks).2.2.2.2.2.2.2.2.1
    | k+10 => omega
theorem full20 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 20=true := by
  apply combine_root 20 _ (piece46 blocks).2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 10 at hk
    match k with
    | 0 => exact (piece45 blocks).2.2.2.2.2.2.2.2.2.2.1
    | 1 => exact (piece45 blocks).2.2.2.2.2.2.2.2.2.2.2.1
    | 2 => exact (piece45 blocks).2.2.2.2.2.2.2.2.2.2.2.2
    | 3 => exact (piece46 blocks).1
    | 4 => exact (piece46 blocks).2.1
    | 5 => exact (piece46 blocks).2.2.1
    | 6 => exact (piece46 blocks).2.2.2.1
    | 7 => exact (piece46 blocks).2.2.2.2.1
    | 8 => exact (piece46 blocks).2.2.2.2.2.1
    | 9 => exact (piece46 blocks).2.2.2.2.2.2.1
    | k+10 => omega
theorem full21 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 21=true := by
  apply combine_root 21 _ (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 9 at hk
    match k with
    | 0 => exact (piece46 blocks).2.2.2.2.2.2.2.2.1
    | 1 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.1
    | 2 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.1
    | 3 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.1
    | 4 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.1
    | 5 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 6 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 7 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 8 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | k+9 => omega
theorem full22 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 22=true := by
  apply combine_root 22 _ (piece47 blocks).2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 9 at hk
    match k with
    | 0 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 1 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 2 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 3 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 4 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 5 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 6 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 7 => exact (piece46 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    | 8 => exact (piece47 blocks).1
    | k+9 => omega
theorem full23 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 23=true := by
  apply combine_root 23 _ (piece47 blocks).2.2.2.2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 8 at hk
    match k with
    | 0 => exact (piece47 blocks).2.2.1
    | 1 => exact (piece47 blocks).2.2.2.1
    | 2 => exact (piece47 blocks).2.2.2.2.1
    | 3 => exact (piece47 blocks).2.2.2.2.2.1
    | 4 => exact (piece47 blocks).2.2.2.2.2.2.1
    | 5 => exact (piece47 blocks).2.2.2.2.2.2.2.1
    | 6 => exact (piece47 blocks).2.2.2.2.2.2.2.2.1
    | 7 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.1
    | k+8 => omega
theorem full24 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 24=true := by
  apply combine_root 24 _ (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 7 at hk
    match k with
    | 0 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.1
    | 1 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.1
    | 2 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 3 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 4 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 5 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 6 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | k+7 => omega
theorem full25 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 25=true := by
  apply combine_root 25 _ (piece48 blocks).1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 7 at hk
    match k with
    | 0 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 1 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 2 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 3 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 4 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 5 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    | 6 => exact (piece47 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    | k+7 => omega
theorem full26 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 26=true := by
  apply combine_root 26 _ (piece48 blocks).2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 6 at hk
    match k with
    | 0 => exact (piece48 blocks).2.1
    | 1 => exact (piece48 blocks).2.2.1
    | 2 => exact (piece48 blocks).2.2.2.1
    | 3 => exact (piece48 blocks).2.2.2.2.1
    | 4 => exact (piece48 blocks).2.2.2.2.2.1
    | 5 => exact (piece48 blocks).2.2.2.2.2.2.1
    | k+6 => omega
theorem full27 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 27=true := by
  apply combine_root 27 _ (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  apply combine_bands 4
  · decide +kernel
  · rintro ⟨k,hk⟩
    change k < 5 at hk
    match k with
    | 0 => exact (piece48 blocks).2.2.2.2.2.2.2.2.1
    | 1 => exact (piece48 blocks).2.2.2.2.2.2.2.2.2.1
    | 2 => exact (piece48 blocks).2.2.2.2.2.2.2.2.2.2.1
    | 3 => exact (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.1
    | 4 => exact (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.1
    | k+5 => omega
theorem full28 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 28=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full29 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 29=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full30 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 30=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full31 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 31=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full32 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 32=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full33 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 33=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full34 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 34=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full35 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 35=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full36 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 36=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full37 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 37=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full38 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 38=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem full39 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 39=true := (piece48 blocks).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem full40 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 40=true := (piece49 blocks).1
theorem full41 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 41=true := (piece49 blocks).2.1
theorem full42 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 42=true := (piece49 blocks).2.2.1
theorem full43 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 43=true := (piece49 blocks).2.2.2.1
theorem full44 (blocks : pinwheel_six_team_completed_prefix_checks 50) : root 44=true := (piece49 blocks).2.2.2.2
end SixTree2742

theorem pinwheel_six_team_complete_blocks_imply_prefix_checks (blocks : pinwheel_six_team_completed_prefix_checks 50) : ∀ p : ℕ, 2 ≤ p → p < 45 → pinwheel_six_team_prefix_check p = true := by
  intro p lo hi
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
  match i with
  | 0 => exact SixTree2742.full2 blocks
  | 1 => exact SixTree2742.full3 blocks
  | 2 => exact SixTree2742.full4 blocks
  | 3 => exact SixTree2742.full5 blocks
  | 4 => exact SixTree2742.full6 blocks
  | 5 => exact SixTree2742.full7 blocks
  | 6 => exact SixTree2742.full8 blocks
  | 7 => exact SixTree2742.full9 blocks
  | 8 => exact SixTree2742.full10 blocks
  | 9 => exact SixTree2742.full11 blocks
  | 10 => exact SixTree2742.full12 blocks
  | 11 => exact SixTree2742.full13 blocks
  | 12 => exact SixTree2742.full14 blocks
  | 13 => exact SixTree2742.full15 blocks
  | 14 => exact SixTree2742.full16 blocks
  | 15 => exact SixTree2742.full17 blocks
  | 16 => exact SixTree2742.full18 blocks
  | 17 => exact SixTree2742.full19 blocks
  | 18 => exact SixTree2742.full20 blocks
  | 19 => exact SixTree2742.full21 blocks
  | 20 => exact SixTree2742.full22 blocks
  | 21 => exact SixTree2742.full23 blocks
  | 22 => exact SixTree2742.full24 blocks
  | 23 => exact SixTree2742.full25 blocks
  | 24 => exact SixTree2742.full26 blocks
  | 25 => exact SixTree2742.full27 blocks
  | 26 => exact SixTree2742.full28 blocks
  | 27 => exact SixTree2742.full29 blocks
  | 28 => exact SixTree2742.full30 blocks
  | 29 => exact SixTree2742.full31 blocks
  | 30 => exact SixTree2742.full32 blocks
  | 31 => exact SixTree2742.full33 blocks
  | 32 => exact SixTree2742.full34 blocks
  | 33 => exact SixTree2742.full35 blocks
  | 34 => exact SixTree2742.full36 blocks
  | 35 => exact SixTree2742.full37 blocks
  | 36 => exact SixTree2742.full38 blocks
  | 37 => exact SixTree2742.full39 blocks
  | 38 => exact SixTree2742.full40 blocks
  | 39 => exact SixTree2742.full41 blocks
  | 40 => exact SixTree2742.full42 blocks
  | 41 => exact SixTree2742.full43 blocks
  | 42 => exact SixTree2742.full44 blocks
  | i+43 => omega
