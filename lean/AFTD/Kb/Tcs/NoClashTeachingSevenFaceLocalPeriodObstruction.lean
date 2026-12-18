import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingCriticalSyndromeSizeLeSeven
import AFTD.Kb.Tcs.NoClashTeachingSyndromeSquareTwist
import AFTD.Kb.Tcs.NoClashTeachingThreeFaceAllMasks
import AFTD.Kb.Tcs.NoClashTeachingChartNormalization
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase0
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase1
import AFTD.Kb.Tcs.NoClashTeachingVerticalCase2
import AFTD.Kb.Tcs.NoClashTeachingThreeFourFaceSources
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.Tcs.NoClashTeachingEdgeSaturation
import AFTD.Kb.Tcs.F

/-!
# no_clash_teaching_seven_face_local_period_obstruction

Topic: learning   Node: f6bc3903ba91

Provenance: original. Related work: OP-3946, translation symmetries of omitted codes in the critical-density problem posed here. Related to arXiv:2205.02792 Open Problem 3, arXiv:2612.23478 Lemma 39 and arXiv:0903.2749 Section VII.

Let X be a finite set of 2p+1 coordinates, where p is a positive integer. Let H be a class of Boolean words on X with (|X|+1) times its size at least |X| times 2 to the power |X|. Suppose each member is assigned at most p teaching coordinates so that any two distinct members differ in at least one coordinate belonging to the union of their assignments. Choose seven distinct coordinates indexed by i = 0 through 6. Fix a word v outside H and another coordinate l outside the seven. Then for some triple of indices i,j,k with bitwise XOR of i+1 and j+1 equal to k+1 there is a word w outside H which agrees with v off the seven chosen coordinates except possibly at l and at one further coordinate, such that flipping the three coordinates with indices i,j,k in w gives a member of H.
-/

open Finset StablePuncture NCTriple
namespace NCPeriod
open NCTwist NCExtend NCChart NCStack
local notation "F" => StablePuncture.flip
def six : Finset ℕ := {4, 9, 18, 35, 31, 46}

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4000 in
lemma six_bad (D : ℕ → Fin 6 → Prop)
    (edge : ∀ x < 64, ∀ i, D (step x i) i ↔ ¬ D x i)
    (hole : ∀ c ∈ six, ∀ i, ¬ D c i)
    (tour : ∀ c ∈ six, ∀ i j, i ≠ j → D (step c i) j ∨ D (step c j) i)
    (square : ∀ x < 64, ∀ i j, i ≠ j →
      ¬(D x i ∧ D x j ∧ D (step (step x i) j) i ∧ D (step (step x i) j) j))
    (mixed : ∀ x < 64, ∀ i j, i ≠ j →
      ¬ (D x i ∧ D (step x j) j ∧ D (step (step x i) j) i ∧ D (step x i) j))
    (triple : ∀ x < 64, ∀ i j k, i ≠ k → j ≠ k →
      ¬ (D x i ∧ D x j ∧ D x k ∧ D (step (step (step x i) j) k) i ∧
        D (step (step (step x i) j) k) j ∧ D (step (step (step x i) j) k) k))
    (a : D 0 0) (d : D 2 0) (eq : D 0 1 ↔ D 1 1) : False := by
  have h0 : ¬ (D 8 1 ∧ D 12 2 ∧ D 14 1 ∧ D 10 2) := mixed 8 (by decide) 1 2 (by decide)
  have h1 : ¬ (D 1 2 ∧ D 33 5 ∧ D 37 2 ∧ D 5 5) := mixed 1 (by decide) 2 5 (by decide)
  have h2 : ¬ (D 0 1 ∧ D 0 5 ∧ D 34 1 ∧ D 34 5) := square 0 (by decide) 1 5 (by decide)
  have h3 : ¬ (D 6 1 ∧ D 6 5 ∧ D 36 1 ∧ D 36 5) := square 6 (by decide) 1 5 (by decide)
  have h4 : ¬ (D 10 2 ∧ D 26 4 ∧ D 30 2 ∧ D 14 4) := mixed 10 (by decide) 2 4 (by decide)
  have h5 : ¬ D 31 4 := hole 31 (by decide) 4
  have h6 : ¬ (D 3 1 ∧ D 7 2 ∧ D 5 1 ∧ D 1 2) := mixed 3 (by decide) 1 2 (by decide)
  have h7 : ¬ (D 13 0 ∧ D 13 5 ∧ D 44 0 ∧ D 44 5) := square 13 (by decide) 0 5 (by decide)
  have h8 : D 26 4 ∨ D 2 3 := tour 18 (by decide) 3 4 (by decide)
  have h9 : D 2 5 ∨ D 50 4 := tour 18 (by decide) 4 5 (by decide)
  have h10 : ¬ (D 0 1 ∧ D 0 2 ∧ D 6 1 ∧ D 6 2) := square 0 (by decide) 1 2 (by decide)
  have h11 : ¬ (D 13 0 ∧ D 15 1 ∧ D 14 0 ∧ D 12 1) := mixed 13 (by decide) 0 1 (by decide)
  have h12 : ¬ D 35 0 := hole 35 (by decide) 0
  have h13 : D 30 4 ∨ D 15 0 := tour 31 (by decide) 0 4 (by decide)
  have h14 : D 44 5 ∨ D 14 1 := tour 46 (by decide) 1 5 (by decide)
  have h15 : D 34 3 ∨ D 43 0 := tour 35 (by decide) 0 3 (by decide)
  have h16 : ¬ (D 10 0 ∧ D 10 5 ∧ D 43 0 ∧ D 43 5) := square 10 (by decide) 0 5 (by decide)
  have h17 : ¬ (D 14 3 ∧ D 30 4 ∧ D 22 3 ∧ D 6 4) := mixed 14 (by decide) 3 4 (by decide)
  have h18 : ¬ D 31 2 := hole 31 (by decide) 2
  have h19 : D 19 2 ∨ D 22 0 := tour 18 (by decide) 0 2 (by decide)
  have h20 : D 22 3 ∨ D 26 2 := tour 18 (by decide) 2 3 (by decide)
  have h21 : ¬ (D 2 2 ∧ D 34 5 ∧ D 38 2 ∧ D 6 5) := mixed 2 (by decide) 2 5 (by decide)
  have h22 : ¬ (D 15 0 ∧ D 15 4 ∧ D 30 0 ∧ D 30 4) := square 15 (by decide) 0 4 (by decide)
  have h23 : D 0 3 ∨ D 12 2 := tour 4 (by decide) 2 3 (by decide)
  have h24 : ¬ (D 32 0 ∧ D 36 2 ∧ D 37 0 ∧ D 33 2) := mixed 32 (by decide) 0 2 (by decide)
  have h25 : ¬ D 46 0 := hole 46 (by decide) 0
  have h26 : D 8 2 ∨ D 13 0 := tour 9 (by decide) 0 2 (by decide)
  have h27 : ¬ (D 0 1 ∧ D 8 3 ∧ D 10 1 ∧ D 2 3) := mixed 0 (by decide) 1 3 (by decide)
  have h28 : D 6 2 ∨ D 0 1 := tour 4 (by decide) 1 2 (by decide)
  have h29 : ¬ D 4 1 := hole 4 (by decide) 1
  have h30 : D 11 3 ∨ D 1 1 := tour 9 (by decide) 1 3 (by decide)
  have h31 : ¬ (D 11 1 ∧ D 11 2 ∧ D 13 1 ∧ D 13 2) := square 11 (by decide) 1 2 (by decide)
  have h32 : ¬ (D 2 0 ∧ D 2 3 ∧ D 11 0 ∧ D 11 3) := square 2 (by decide) 0 3 (by decide)
  have h33 : D 42 5 ∨ D 14 2 := tour 46 (by decide) 2 5 (by decide)
  have h34 : ¬ (D 6 1 ∧ D 6 3 ∧ D 12 1 ∧ D 12 3) := square 6 (by decide) 1 3 (by decide)
  have h35 : ¬ (D 13 1 ∧ D 13 5 ∧ D 47 1 ∧ D 47 5) := square 13 (by decide) 1 5 (by decide)
  have h36 : D 33 5 ∨ D 3 1 := tour 35 (by decide) 1 5 (by decide)
  have h37 : ¬ (D 11 0 ∧ D 11 4 ∧ D 26 0 ∧ D 26 4) := square 11 (by decide) 0 4 (by decide)
  have h38 : D 5 5 ∨ D 36 0 := tour 4 (by decide) 0 5 (by decide)
  have h39 : D 27 3 ∨ D 23 2 := tour 31 (by decide) 2 3 (by decide)
  have h40 : D 12 5 ∨ D 36 3 := tour 4 (by decide) 3 5 (by decide)
  have h41 : D 43 5 ∨ D 3 3 := tour 35 (by decide) 3 5 (by decide)
  have h42 : ¬ (D 15 2 ∧ D 47 5 ∧ D 43 2 ∧ D 11 5) := mixed 15 (by decide) 2 5 (by decide)
  have h43 : D 47 5 ∨ D 14 0 := tour 46 (by decide) 0 5 (by decide)
  have h44 : D 8 1 ∨ D 11 0 := tour 9 (by decide) 0 1 (by decide)
  have h45 : D 42 3 ∨ D 38 2 := tour 46 (by decide) 2 3 (by decide)
  have h46 : ¬ D 18 2 := hole 18 (by decide) 2
  have h47 : D 47 3 ∨ D 38 0 := tour 46 (by decide) 0 3 (by decide)
  have h48 : D 6 3 ∨ D 12 1 := tour 4 (by decide) 1 3 (by decide)
  have h49 : ¬ (D 43 1 ∧ D 47 2 ∧ D 45 1 ∧ D 41 2) := mixed 43 (by decide) 1 2 (by decide)
  have h50 : ¬ (D 10 3 ∧ D 10 5 ∧ D 34 3 ∧ D 34 5) := square 10 (by decide) 3 5 (by decide)
  have h51 : D 11 2 ∨ D 13 1 := tour 9 (by decide) 1 2 (by decide)
  have h52 : ¬ D 46 5 := hole 46 (by decide) 5
  have h53 : D 34 2 ∨ D 39 0 := tour 35 (by decide) 0 2 (by decide)
  have h54 : ¬ (D 15 2 ∧ D 15 5 ∧ D 43 2 ∧ D 43 5) := square 15 (by decide) 2 5 (by decide)
  have h55 : D 0 5 ∨ D 36 2 := tour 4 (by decide) 2 5 (by decide)
  have h56 : ¬ D 4 2 := hole 4 (by decide) 2
  have h57 : ¬ D 31 0 := hole 31 (by decide) 0
  have h58 : ¬ D 18 4 := hole 18 (by decide) 4
  have h59 : ¬ (D 10 0 ∧ D 14 2 ∧ D 15 0 ∧ D 11 2) := mixed 10 (by decide) 0 2 (by decide)
  have h60 : ¬ (D 2 0 ∧ D 10 3 ∧ D 11 0 ∧ D 3 3) := mixed 2 (by decide) 0 3 (by decide)
  have h61 : ¬ (D 14 3 ∧ D 14 5 ∧ D 38 3 ∧ D 38 5) := square 14 (by decide) 3 5 (by decide)
  have h62 : D 19 5 ∨ D 50 0 := tour 18 (by decide) 0 5 (by decide)
  have h63 : ¬ (D 13 0 ∧ D 13 1 ∧ D 14 0 ∧ D 14 1) := square 13 (by decide) 0 1 (by decide)
  have h64 : ¬ (D 11 3 ∧ D 27 4 ∧ D 19 3 ∧ D 3 4) := mixed 11 (by decide) 3 4 (by decide)
  have h65 : ¬ (D 2 1 ∧ D 2 3 ∧ D 8 1 ∧ D 8 3) := square 2 (by decide) 1 3 (by decide)
  have h66 : ¬ (D 2 2 ∧ D 10 3 ∧ D 14 2 ∧ D 6 3) := mixed 2 (by decide) 2 3 (by decide)
  have h67 : D 34 4 ∨ D 51 0 := tour 35 (by decide) 0 4 (by decide)
  have h68 : ¬ (D 44 0 ∧ D 44 1 ∧ D 47 0 ∧ D 47 1) := square 44 (by decide) 0 1 (by decide)
  have h69 : ¬ (D 32 1 ∧ D 36 2 ∧ D 38 1 ∧ D 34 2) := mixed 32 (by decide) 1 2 (by decide)
  have h70 : ¬ (D 0 0 ∧ D 0 2 ∧ D 5 0 ∧ D 5 2) := square 0 (by decide) 0 2 (by decide)
  have h71 : ¬ (D 2 2 ∧ D 2 4 ∧ D 22 2 ∧ D 22 4) := square 2 (by decide) 2 4 (by decide)
  have h72 : ¬ (D 33 0 ∧ D 33 1 ∧ D 34 0 ∧ D 34 1) := square 33 (by decide) 0 1 (by decide)
  have h73 : ¬ (D 12 2 ∧ D 44 5 ∧ D 40 2 ∧ D 8 5) := mixed 12 (by decide) 2 5 (by decide)
  have h74 : ¬ (D 10 0 ∧ D 26 4 ∧ D 27 0 ∧ D 11 4) := mixed 10 (by decide) 0 4 (by decide)
  have h75 : D 27 4 ∨ D 15 2 := tour 31 (by decide) 2 4 (by decide)
  have h76 : ¬ (D 40 0 ∧ D 44 2 ∧ D 45 0 ∧ D 41 2) := mixed 40 (by decide) 0 2 (by decide)
  have h77 : ¬ (D 14 2 ∧ D 14 5 ∧ D 42 2 ∧ D 42 5) := square 14 (by decide) 2 5 (by decide)
  have h78 : ¬ (D 10 1 ∧ D 10 2 ∧ D 12 1 ∧ D 12 2) := square 10 (by decide) 1 2 (by decide)
  have h79 : ¬ D 4 3 := hole 4 (by decide) 3
  have h80 : D 33 3 ∨ D 43 1 := tour 35 (by decide) 1 3 (by decide)
  have h81 : ¬ (D 6 2 ∧ D 6 5 ∧ D 34 2 ∧ D 34 5) := square 6 (by decide) 2 5 (by decide)
  have h82 : D 8 5 ∨ D 41 0 := tour 9 (by decide) 0 5 (by decide)
  have h83 : D 51 5 ∨ D 3 4 := tour 35 (by decide) 4 5 (by decide)
  have h84 : ¬ (D 8 0 ∧ D 8 1 ∧ D 11 0 ∧ D 11 1) := square 8 (by decide) 0 1 (by decide)
  have h85 : ¬ D 46 3 := hole 46 (by decide) 3
  have h86 : D 5 1 ∨ D 6 0 := tour 4 (by decide) 0 1 (by decide)
  have h87 : ¬ D 4 0 := hole 4 (by decide) 0
  have h88 : ¬ (D 38 2 ∧ D 38 3 ∧ D 42 2 ∧ D 42 3) := square 38 (by decide) 2 3 (by decide)
  have h89 : ¬ (D 2 0 ∧ D 6 2 ∧ D 7 0 ∧ D 3 2) := mixed 2 (by decide) 0 2 (by decide)
  have h90 : ¬ D 46 1 := hole 46 (by decide) 1
  have h91 : ¬ (D 6 3 ∧ D 6 4 ∧ D 30 3 ∧ D 30 4) := square 6 (by decide) 3 4 (by decide)
  have h92 : ¬ D 4 5 := hole 4 (by decide) 5
  have h93 : ¬ (D 2 3 ∧ D 34 5 ∧ D 42 3 ∧ D 10 5) := mixed 2 (by decide) 3 5 (by decide)
  have h94 : D 13 5 ∨ D 41 2 := tour 9 (by decide) 2 5 (by decide)
  have h95 : D 30 3 ∨ D 23 0 := tour 31 (by decide) 0 3 (by decide)
  have h96 : ¬ (D 36 0 ∧ D 36 2 ∧ D 36 3 ∧ D 41 0 ∧ D 41 2 ∧ D 41 3) := triple 36 (by decide) 0 2 3 (by decide) (by decide)
  have h97 : D 1 5 ∨ D 41 3 := tour 9 (by decide) 3 5 (by decide)
  have h98 : ¬ (D 15 2 ∧ D 15 4 ∧ D 27 2 ∧ D 27 4) := square 15 (by decide) 2 4 (by decide)
  have h99 : ¬ (D 6 0 ∧ D 6 2 ∧ D 6 3 ∧ D 11 0 ∧ D 11 2 ∧ D 11 3) := triple 6 (by decide) 0 2 3 (by decide) (by decide)
  have h100 : ¬ D 35 1 := hole 35 (by decide) 1
  have h101 : ¬ D 9 1 := hole 9 (by decide) 1
  have h102 : D 11 5 ∨ D 41 1 := tour 9 (by decide) 1 5 (by decide)
  have h103 : D 19 3 ∨ D 26 0 := tour 18 (by decide) 0 3 (by decide)
  have h104 : ¬ (D 6 2 ∧ D 6 3 ∧ D 10 2 ∧ D 10 3) := square 6 (by decide) 2 3 (by decide)
  have h105 : ¬ D 9 0 := hole 9 (by decide) 0
  have h106 : D 8 3 ∨ D 1 0 := tour 9 (by decide) 0 3 (by decide)
  have h107 : ¬ (D 14 2 ∧ D 14 4 ∧ D 26 2 ∧ D 26 4) := square 14 (by decide) 2 4 (by decide)
  have h108 : D 30 2 ∨ D 27 0 := tour 31 (by decide) 0 2 (by decide)
  have h109 : ¬ D 46 2 := hole 46 (by decide) 2
  have h110 : ¬ (D 8 0 ∧ D 12 2 ∧ D 13 0 ∧ D 9 2) := mixed 8 (by decide) 0 2 (by decide)
  have h111 : D 34 1 ∨ D 33 0 := tour 35 (by decide) 0 1 (by decide)
  have h112 : ¬ (D 10 0 ∧ D 42 5 ∧ D 43 0 ∧ D 11 5) := mixed 10 (by decide) 0 5 (by decide)
  have h113 : ¬ (D 14 0 ∧ D 14 5 ∧ D 47 0 ∧ D 47 5) := square 14 (by decide) 0 5 (by decide)
  have h114 : ¬ (D 3 3 ∧ D 3 4 ∧ D 27 3 ∧ D 27 4) := square 3 (by decide) 3 4 (by decide)
  have h115 : D 39 3 ∨ D 43 2 := tour 35 (by decide) 2 3 (by decide)
  have h116 : D 34 5 ∨ D 3 0 := tour 35 (by decide) 0 5 (by decide)
  have h117 : ¬ (D 0 0 ∧ D 0 5 ∧ D 33 0 ∧ D 33 5) := square 0 (by decide) 0 5 (by decide)
  have h118 : D 47 1 ∨ D 44 0 := tour 46 (by decide) 0 1 (by decide)
  have h119 : D 1 0 ↔ ¬ D 0 0 := edge 0 (by decide) 0
  have h120 : D 2 1 ↔ ¬ D 0 1 := edge 0 (by decide) 1
  have h121 : D 4 2 ↔ ¬ D 0 2 := edge 0 (by decide) 2
  have h122 : D 8 3 ↔ ¬ D 0 3 := edge 0 (by decide) 3
  have h125 : D 3 1 ↔ ¬ D 1 1 := edge 1 (by decide) 1
  have h126 : D 5 2 ↔ ¬ D 1 2 := edge 1 (by decide) 2
  have h129 : D 33 5 ↔ ¬ D 1 5 := edge 1 (by decide) 5
  have h130 : D 3 0 ↔ ¬ D 2 0 := edge 2 (by decide) 0
  have h131 : D 6 2 ↔ ¬ D 2 2 := edge 2 (by decide) 2
  have h132 : D 10 3 ↔ ¬ D 2 3 := edge 2 (by decide) 3
  have h133 : D 18 4 ↔ ¬ D 2 4 := edge 2 (by decide) 4
  have h134 : D 34 5 ↔ ¬ D 2 5 := edge 2 (by decide) 5
  have h135 : D 7 2 ↔ ¬ D 3 2 := edge 3 (by decide) 2
  have h136 : D 11 3 ↔ ¬ D 3 3 := edge 3 (by decide) 3
  have h139 : D 5 0 ↔ ¬ D 4 0 := edge 4 (by decide) 0
  have h140 : D 6 1 ↔ ¬ D 4 1 := edge 4 (by decide) 1
  have h141 : D 12 3 ↔ ¬ D 4 3 := edge 4 (by decide) 3
  have h143 : D 36 5 ↔ ¬ D 4 5 := edge 4 (by decide) 5
  have h148 : D 7 0 ↔ ¬ D 6 0 := edge 6 (by decide) 0
  have h149 : D 14 3 ↔ ¬ D 6 3 := edge 6 (by decide) 3
  have h150 : D 22 4 ↔ ¬ D 6 4 := edge 6 (by decide) 4
  have h151 : D 38 5 ↔ ¬ D 6 5 := edge 6 (by decide) 5
  have h155 : D 9 0 ↔ ¬ D 8 0 := edge 8 (by decide) 0
  have h156 : D 10 1 ↔ ¬ D 8 1 := edge 8 (by decide) 1
  have h157 : D 12 2 ↔ ¬ D 8 2 := edge 8 (by decide) 2
  have h160 : D 11 1 ↔ ¬ D 9 1 := edge 9 (by decide) 1
  have h161 : D 13 2 ↔ ¬ D 9 2 := edge 9 (by decide) 2
  have h164 : D 11 0 ↔ ¬ D 10 0 := edge 10 (by decide) 0
  have h165 : D 14 2 ↔ ¬ D 10 2 := edge 10 (by decide) 2
  have h167 : D 42 5 ↔ ¬ D 10 5 := edge 10 (by decide) 5
  have h168 : D 15 2 ↔ ¬ D 11 2 := edge 11 (by decide) 2
  have h169 : D 27 4 ↔ ¬ D 11 4 := edge 11 (by decide) 4
  have h170 : D 43 5 ↔ ¬ D 11 5 := edge 11 (by decide) 5
  have h172 : D 14 1 ↔ ¬ D 12 1 := edge 12 (by decide) 1
  have h174 : D 44 5 ↔ ¬ D 12 5 := edge 12 (by decide) 5
  have h175 : D 15 1 ↔ ¬ D 13 1 := edge 13 (by decide) 1
  have h178 : D 15 0 ↔ ¬ D 14 0 := edge 14 (by decide) 0
  have h179 : D 30 4 ↔ ¬ D 14 4 := edge 14 (by decide) 4
  have h180 : D 46 5 ↔ ¬ D 14 5 := edge 14 (by decide) 5
  have h181 : D 31 4 ↔ ¬ D 15 4 := edge 15 (by decide) 4
  have h182 : D 47 5 ↔ ¬ D 15 5 := edge 15 (by decide) 5
  have h193 : D 22 2 ↔ ¬ D 18 2 := edge 18 (by decide) 2
  have h196 : D 23 2 ↔ ¬ D 19 2 := edge 19 (by decide) 2
  have h197 : D 27 3 ↔ ¬ D 19 3 := edge 19 (by decide) 3
  have h198 : D 51 5 ↔ ¬ D 19 5 := edge 19 (by decide) 5
  have h206 : D 23 0 ↔ ¬ D 22 0 := edge 22 (by decide) 0
  have h207 : D 30 3 ↔ ¬ D 22 3 := edge 22 (by decide) 3
  have h218 : D 27 0 ↔ ¬ D 26 0 := edge 26 (by decide) 0
  have h219 : D 30 2 ↔ ¬ D 26 2 := edge 26 (by decide) 2
  have h221 : D 31 2 ↔ ¬ D 27 2 := edge 27 (by decide) 2
  have h228 : D 31 0 ↔ ¬ D 30 0 := edge 30 (by decide) 0
  have h231 : D 33 0 ↔ ¬ D 32 0 := edge 32 (by decide) 0
  have h232 : D 34 1 ↔ ¬ D 32 1 := edge 32 (by decide) 1
  have h236 : D 35 1 ↔ ¬ D 33 1 := edge 33 (by decide) 1
  have h237 : D 37 2 ↔ ¬ D 33 2 := edge 33 (by decide) 2
  have h238 : D 41 3 ↔ ¬ D 33 3 := edge 33 (by decide) 3
  have h240 : D 35 0 ↔ ¬ D 34 0 := edge 34 (by decide) 0
  have h241 : D 38 2 ↔ ¬ D 34 2 := edge 34 (by decide) 2
  have h242 : D 42 3 ↔ ¬ D 34 3 := edge 34 (by decide) 3
  have h243 : D 50 4 ↔ ¬ D 34 4 := edge 34 (by decide) 4
  have h247 : D 37 0 ↔ ¬ D 36 0 := edge 36 (by decide) 0
  have h248 : D 38 1 ↔ ¬ D 36 1 := edge 36 (by decide) 1
  have h254 : D 39 0 ↔ ¬ D 38 0 := edge 38 (by decide) 0
  have h255 : D 46 3 ↔ ¬ D 38 3 := edge 38 (by decide) 3
  have h257 : D 47 3 ↔ ¬ D 39 3 := edge 39 (by decide) 3
  have h259 : D 41 0 ↔ ¬ D 40 0 := edge 40 (by decide) 0
  have h261 : D 44 2 ↔ ¬ D 40 2 := edge 40 (by decide) 2
  have h263 : D 43 1 ↔ ¬ D 41 1 := edge 41 (by decide) 1
  have h267 : D 46 2 ↔ ¬ D 42 2 := edge 42 (by decide) 2
  have h269 : D 47 2 ↔ ¬ D 43 2 := edge 43 (by decide) 2
  have h271 : D 45 0 ↔ ¬ D 44 0 := edge 44 (by decide) 0
  have h272 : D 46 1 ↔ ¬ D 44 1 := edge 44 (by decide) 1
  have h274 : D 47 1 ↔ ¬ D 45 1 := edge 45 (by decide) 1
  have h276 : D 47 0 ↔ ¬ D 46 0 := edge 46 (by decide) 0
  have h286 : D 51 0 ↔ ¬ D 50 0 := edge 50 (by decide) 0
  have h311 : D 2 1 ↔ ¬ D 1 1 := (edge 0 (by decide) 1).trans (not_congr eq)
  have z1 : D 0 2 := Classical.byContradiction (mt h121.mpr h56)
  have z2 : D 2 4 := Classical.byContradiction (mt h133.mpr h58)
  have z3 : D 5 0 := h139.mpr h87
  have z4 : D 6 1 := h140.mpr h29
  have z5 : D 12 3 := h141.mpr h79
  have z6 : D 36 5 := h143.mpr h92
  have z7 : D 8 0 := Classical.byContradiction (mt h155.mpr h105)
  have z8 : D 11 1 := h160.mpr h101
  have z9 : D 14 5 := Classical.byContradiction (mt h180.mpr h52)
  have z10 : D 15 4 := Classical.byContradiction (mt h181.mpr h5)
  have z11 : D 22 2 := h193.mpr h46
  have z12 : D 27 2 := Classical.byContradiction (mt h221.mpr h18)
  have z13 : D 30 0 := Classical.byContradiction (mt h228.mpr h57)
  have z14 : D 33 1 := Classical.byContradiction (mt h236.mpr h100)
  have z15 : D 34 0 := Classical.byContradiction (mt h240.mpr h12)
  have z16 : D 38 3 := Classical.byContradiction (mt h255.mpr h85)
  have z17 : D 42 2 := Classical.byContradiction (mt h267.mpr h109)
  have z18 : D 44 1 := Classical.byContradiction (mt h272.mpr h90)
  have z19 : D 47 0 := h276.mpr h25
  have z20 : ¬ D 5 2 := fun hq => h70 ⟨a, z1, z3, hq⟩
  have z21 : ¬ D 1 0 := fun hq => h119.mp hq a
  have z22 : D 8 3 := h106.resolve_right z21
  have z23 : ¬ D 0 3 := h122.mp z22
  have z24 : D 12 2 := h23.resolve_left z23
  have z25 : D 1 2 := Classical.byContradiction (mt h126.mpr z20)
  have z26 : ¬ D 8 2 := h157.mp z24
  have z27 : D 13 0 := h26.resolve_left z26
  have z28 : ¬ D 9 2 := fun hq => h110 ⟨z7, z24, z27, hq⟩
  have z29 : D 13 2 := h161.mpr z28
  have z31 : ¬ D 3 0 := fun hq => h130.mp hq d
  have z32 : D 34 5 := h116.resolve_right z31
  have z33 : ¬ D 2 5 := h134.mp z32
  have z34 : D 50 4 := h9.resolve_left z33
  have z35 : ¬ D 34 4 := h243.mp z34
  have z36 : D 51 0 := h67.resolve_left z35
  have z37 : ¬ D 50 0 := h286.mp z36
  have z38 : D 19 5 := h62.resolve_right z37
  have z39 : ¬ D 51 5 := fun hq => h198.mp hq z38
  have z40 : D 3 4 := h83.resolve_left z39
  by_cases z42 : D 6 2
  · have z43 : ¬ D 0 1 := fun hq => h10 ⟨hq, z1, z4, z42⟩
    have z44 : D 2 1 := h120.mpr z43
    have z46 : ¬ D 1 1 := h311.mp z44
    have z47 : D 11 3 := h30.resolve_right z46
    have z48 : D 3 1 := h125.mpr z46
    have z49 : ¬ D 3 3 := h136.mp z47
    have z50 : D 43 5 := h41.resolve_right z49
    by_cases z58 : D 2 3
    · have z59 : ¬ D 11 0 := fun hq => h32 ⟨d, z58, hq, z47⟩
      have z60 : D 8 1 := h44.resolve_right z59
      exact (show ¬ D 2 1 from fun hq => h65 ⟨hq, z58, z60, z22⟩) z44
    · have z61 : D 26 4 := h8.resolve_right z58
      have z62 : D 10 3 := h132.mpr z58
      by_cases z64 : D 6 3
      · have z65 : ¬ D 12 1 := fun hq => h34 ⟨z4, z64, hq, z5⟩
        have z66 : ¬ D 10 2 := fun hq => h104 ⟨z42, z64, hq, z62⟩
        have z68 : D 14 2 := h165.mpr z66
        have z69 : ¬ D 42 5 := fun hq => h77 ⟨z68, z9, z17, hq⟩
        have z70 : D 10 5 := Classical.byContradiction (mt h167.mpr z69)
        have z71 : ¬ D 34 3 := fun hq => h50 ⟨z62, z70, hq, z32⟩
        have z72 : D 43 0 := h15.resolve_left z71
        have z73 : ¬ D 10 0 := fun hq => h16 ⟨hq, z70, z72, z50⟩
        have z74 : D 11 0 := h164.mpr z73
        have z77 : D 14 1 := h172.mpr z65
        by_cases z84 : D 13 1
        · have z85 : ¬ D 11 2 := fun hq => h31 ⟨z8, hq, z84, z29⟩
          have z86 : ¬ D 14 0 := fun hq => h63 ⟨z27, z84, hq, z77⟩
          have z88 : D 15 2 := h168.mpr z85
          have z89 : ¬ D 27 4 := fun hq => h98 ⟨z88, z10, z12, hq⟩
          have z90 : D 11 4 := Classical.byContradiction (mt h169.mpr z89)
          have z91 : ¬ D 26 0 := fun hq => h37 ⟨z74, z90, hq, z61⟩
          have z92 : D 19 3 := h103.resolve_right z91
          have z94 : D 15 0 := h178.mpr z86
          have z95 : ¬ D 30 4 := fun hq => h22 ⟨z94, z10, z13, hq⟩
          have z96 : D 14 4 := Classical.byContradiction (mt h179.mpr z95)
          have z97 : ¬ D 26 2 := fun hq => h107 ⟨z68, z96, hq, z61⟩
          have z98 : D 22 3 := h20.resolve_right z97
          have z100 : ¬ D 27 3 := fun hq => h197.mp hq z92
          have z101 : D 23 2 := h39.resolve_left z100
          have z102 : ¬ D 19 2 := h196.mp z101
          have z103 : D 22 0 := h19.resolve_left z102
          have z104 : ¬ D 23 0 := fun hq => h206.mp hq z103
          have z105 : D 30 3 := h95.resolve_right z104
          exact (show ¬ D 30 3 from fun hq => h207.mp hq z98) z105
        · have z106 : D 11 2 := h51.resolve_right z84
          have z107 : ¬ D 6 0 := fun hq => h99 ⟨hq, z42, z64, z74, z106, z47⟩
          have z108 : D 5 1 := h86.resolve_right z107
          have z109 : ¬ D 7 2 := fun hq => h6 ⟨z48, hq, z108, z25⟩
          have z110 : D 3 2 := Classical.byContradiction (mt h135.mpr z109)
          have z111 : ¬ D 7 0 := fun hq => h89 ⟨d, z42, hq, z110⟩
          exact z111 (h148.mpr z107)
      · have z112 : D 12 1 := h48.resolve_left z64
        have z113 : D 14 3 := h149.mpr z64
        have z114 : ¬ D 38 5 := fun hq => h61 ⟨z113, z9, z16, hq⟩
        have z115 : D 6 5 := Classical.byContradiction (mt h151.mpr z114)
        have z117 : ¬ D 34 2 := fun hq => h81 ⟨z42, z115, hq, z32⟩
        have z118 : D 39 0 := h53.resolve_left z117
        have z123 : D 38 2 := h241.mpr z117
        have z124 : ¬ D 42 3 := fun hq => h88 ⟨z123, z16, z17, hq⟩
        have z125 : D 34 3 := Classical.byContradiction (mt h242.mpr z124)
        have z126 : ¬ D 10 5 := fun hq => h50 ⟨z62, hq, z125, z32⟩
        have z127 : D 42 5 := h167.mpr z126
        have z128 : ¬ D 14 2 := fun hq => h77 ⟨hq, z9, z17, z127⟩
        have z129 : D 10 2 := Classical.byContradiction (mt h165.mpr z128)
        have z130 : ¬ D 10 1 := fun hq => h78 ⟨hq, z129, z112, z24⟩
        have z131 : D 8 1 := Classical.byContradiction (mt h156.mpr z130)
        have z132 : ¬ D 11 0 := fun hq => h84 ⟨z7, z131, hq, z8⟩
        have z133 : D 10 0 := Classical.byContradiction (mt h164.mpr z132)
        have z136 : ¬ D 38 0 := h254.mp z118
        have z137 : D 47 3 := h47.resolve_right z136
        have z138 : ¬ D 39 3 := h257.mp z137
        have z139 : D 43 2 := h115.resolve_left z138
        by_cases z141 : D 14 0
        · have z142 : ¬ D 15 1 := fun hq => h11 ⟨z27, hq, z141, z112⟩
          have z143 : ¬ D 47 5 := fun hq => h113 ⟨z141, z9, z19, hq⟩
          have z144 : D 13 1 := Classical.byContradiction (mt h175.mpr z142)
          have z145 : ¬ D 11 2 := fun hq => h31 ⟨z8, hq, z144, z29⟩
          have z146 : D 15 2 := h168.mpr z145
          have z147 : ¬ D 15 5 := fun hq => h54 ⟨z146, hq, z139, z50⟩
          exact z143 (h182.mpr z147)
        · have z149 : D 15 0 := h178.mpr z141
          have z150 : ¬ D 30 4 := fun hq => h22 ⟨z149, z10, z13, hq⟩
          have z151 : D 14 4 := Classical.byContradiction (mt h179.mpr z150)
          have z152 : ¬ D 30 2 := fun hq => h4 ⟨z129, z61, hq, z151⟩
          have z153 : D 27 0 := h108.resolve_left z152
          have z154 : ¬ D 11 4 := fun hq => h74 ⟨z133, z61, z153, hq⟩
          have z155 : D 27 4 := h169.mpr z154
          have z156 : ¬ D 19 3 := fun hq => h64 ⟨z47, z155, hq, z40⟩
          have z158 : D 26 0 := h103.resolve_left z156
          exact (show ¬ D 27 0 from fun hq => h218.mp hq z158) z153
  · have z159 : D 0 1 := h28.resolve_left z42
    have z160 : ¬ D 2 1 := fun hq => h120.mp hq z159
    have z161 : D 2 2 := Classical.byContradiction (mt h131.mpr z42)
    have z162 : ¬ D 22 4 := fun hq => h71 ⟨z161, z2, z11, hq⟩
    have z163 : D 6 4 := Classical.byContradiction (mt h150.mpr z162)
    have z164 : D 1 1 := Classical.byContradiction (mt h311.mpr z160)
    have z165 : ¬ D 3 1 := fun hq => h125.mp hq z164
    have z166 : D 33 5 := h36.resolve_right z165
    have z167 : ¬ D 1 5 := h129.mp z166
    have z168 : D 41 3 := h97.resolve_left z167
    have z169 : ¬ D 33 3 := h238.mp z168
    have z170 : D 43 1 := h80.resolve_left z169
    have z171 : ¬ D 41 1 := h263.mp z170
    have z172 : D 11 5 := h102.resolve_right z171
    have z173 : ¬ D 43 5 := fun hq => h170.mp hq z172
    have z174 : D 3 3 := h41.resolve_left z173
    by_cases z176 : D 11 0
    · have z177 : ¬ D 10 3 := fun hq => h60 ⟨d, hq, z176, z174⟩
      have z178 : ¬ D 8 1 := fun hq => h84 ⟨z7, hq, z176, z8⟩
      have z179 : D 2 3 := Classical.byContradiction (mt h132.mpr z177)
      have z180 : ¬ D 10 1 := fun hq => h27 ⟨z159, z22, hq, z179⟩
      exact z180 (h156.mpr z178)
    · have z181 : D 8 1 := h44.resolve_right z176
      have z183 : D 10 0 := Classical.byContradiction (mt h164.mpr z176)
      by_cases z184 : D 14 2
      · have z185 : ¬ D 42 5 := fun hq => h77 ⟨z184, z9, z17, hq⟩
        have z187 : D 10 5 := Classical.byContradiction (mt h167.mpr z185)
        by_cases z188 : D 6 3
        · have z189 : ¬ D 12 1 := fun hq => h34 ⟨z4, z188, hq, z5⟩
          have z190 : ¬ D 10 3 := fun hq => h66 ⟨z161, hq, z184, z188⟩
          have z191 : D 2 3 := Classical.byContradiction (mt h132.mpr z190)
          have z192 : ¬ D 42 3 := fun hq => h93 ⟨z191, z32, hq, z187⟩
          have z193 : D 38 2 := h45.resolve_left z192
          have z197 : D 14 1 := h172.mpr z189
          have z198 : ¬ D 34 2 := h241.mp z193
          have z199 : D 39 0 := h53.resolve_left z198
          have z201 : ¬ D 38 0 := h254.mp z199
          have z202 : D 47 3 := h47.resolve_right z201
          have z203 : ¬ D 39 3 := h257.mp z202
          have z204 : D 43 2 := h115.resolve_left z203
          by_cases z206 : D 13 1
          · have z207 : ¬ D 11 2 := fun hq => h31 ⟨z8, hq, z206, z29⟩
            have z208 : ¬ D 14 0 := fun hq => h63 ⟨z27, z206, hq, z197⟩
            have z209 : D 47 5 := h43.resolve_right z208
            have z210 : ¬ D 15 2 := fun hq => h42 ⟨hq, z209, z204, z172⟩
            exact z210 (h168.mpr z207)
          · have z211 : D 11 2 := h51.resolve_right z206
            have z212 : ¬ D 15 0 := fun hq => h59 ⟨z183, z184, hq, z211⟩
            have z213 : D 30 4 := h13.resolve_right z212
            have z214 : ¬ D 30 3 := fun hq => h91 ⟨z188, z163, hq, z213⟩
            have z215 : D 23 0 := h95.resolve_left z214
            have z216 : ¬ D 15 2 := fun hq => h168.mp hq z211
            have z217 : D 27 4 := h75.resolve_right z216
            have z218 : ¬ D 27 3 := fun hq => h114 ⟨z174, z40, hq, z217⟩
            have z219 : D 23 2 := h39.resolve_left z218
            have z226 : ¬ D 19 2 := h196.mp z219
            have z227 : D 22 0 := h19.resolve_left z226
            exact (show ¬ D 23 0 from fun hq => h206.mp hq z227) z215
        · have z228 : D 12 1 := h48.resolve_left z188
          have z229 : D 14 3 := h149.mpr z188
          have z230 : ¬ D 38 5 := fun hq => h61 ⟨z229, z9, z16, hq⟩
          have z231 : D 6 5 := Classical.byContradiction (mt h151.mpr z230)
          have z232 : ¬ D 36 1 := fun hq => h3 ⟨z4, z231, hq, z6⟩
          have z233 : ¬ D 38 2 := fun hq => h21 ⟨z161, z32, hq, z231⟩
          have z234 : D 42 3 := h45.resolve_right z233
          have z235 : ¬ D 2 3 := fun hq => h93 ⟨hq, z32, z234, z187⟩
          have z236 : D 26 4 := h8.resolve_right z235
          have z241 : ¬ D 14 1 := fun hq => h172.mp hq z228
          have z242 : D 44 5 := h14.resolve_right z241
          have z243 : ¬ D 12 5 := h174.mp z242
          have z244 : D 36 3 := h40.resolve_left z243
          have z245 : D 34 2 := Classical.byContradiction (mt h241.mpr z233)
          have z246 : D 38 1 := h248.mpr z232
          by_cases z249 : D 0 5
          · have z250 : ¬ D 34 1 := fun hq => h2 ⟨z159, z249, hq, z32⟩
            have z251 : D 33 0 := h111.resolve_left z250
            exact (show ¬ D 0 0 from fun hq => h117 ⟨hq, z249, z251, z166⟩) a
          · have z252 : D 36 2 := h55.resolve_left z249
            have z253 : ¬ D 32 1 := fun hq => h69 ⟨hq, z252, z246, z245⟩
            have z255 : D 34 1 := h232.mpr z253
            have z256 : ¬ D 33 0 := fun hq => h72 ⟨hq, z14, z15, z255⟩
            have z257 : D 32 0 := Classical.byContradiction (mt h231.mpr z256)
            by_cases z259 : D 11 2
            · have z260 : ¬ D 13 1 := fun hq => h31 ⟨z8, z259, hq, z29⟩
              have z261 : ¬ D 15 0 := fun hq => h59 ⟨z183, z184, hq, z259⟩
              have z271 : D 15 1 := h175.mpr z260
              have z272 : ¬ D 14 0 := fun hq => h11 ⟨z27, z271, hq, z228⟩
              exact z261 (h178.mpr z272)
            · have z273 : D 13 1 := h51.resolve_left z259
              have z274 : D 15 2 := h168.mpr z259
              have z275 : ¬ D 27 4 := fun hq => h98 ⟨z274, z10, z12, hq⟩
              have z276 : D 11 4 := Classical.byContradiction (mt h169.mpr z275)
              have z277 : ¬ D 27 0 := fun hq => h74 ⟨z183, z236, hq, z276⟩
              have z278 : D 30 2 := h108.resolve_right z277
              have z281 : ¬ D 26 2 := h219.mp z278
              have z282 : D 22 3 := h20.resolve_right z281
              have z283 : ¬ D 30 4 := fun hq => h17 ⟨z229, hq, z282, z163⟩
              have z284 : D 15 0 := h13.resolve_left z283
              have z285 : ¬ D 14 0 := h178.mp z284
              have z286 : D 47 5 := h43.resolve_right z285
              have z287 : ¬ D 43 2 := fun hq => h42 ⟨z274, z286, hq, z172⟩
              have z301 : D 47 2 := h269.mpr z287
              by_cases z302 : D 13 5
              · have z303 : ¬ D 44 0 := fun hq => h7 ⟨z27, z302, hq, z242⟩
                have z304 : ¬ D 47 1 := fun hq => h35 ⟨z273, z302, hq, z286⟩
                exact z304 (h118.resolve_right z303)
              · have z305 : D 41 2 := h94.resolve_left z302
                have z306 : ¬ D 45 1 := fun hq => h49 ⟨z170, z301, hq, z305⟩
                have z309 : D 47 1 := h274.mpr z306
                have z310 : ¬ D 44 0 := fun hq => h68 ⟨hq, z18, z19, z309⟩
                have z311 : D 45 0 := h271.mpr z310
                by_cases z312 : D 5 5
                · have z313 : ¬ D 37 2 := fun hq => h1 ⟨z25, z166, hq, z312⟩
                  have z315 : D 33 2 := Classical.byContradiction (mt h237.mpr z313)
                  have z316 : ¬ D 37 0 := fun hq => h24 ⟨z257, z252, hq, z315⟩
                  have z317 : D 36 0 := Classical.byContradiction (mt h247.mpr z316)
                  have z318 : ¬ D 41 0 := fun hq => h96 ⟨z317, z252, z244, hq, z305, z168⟩
                  have z319 : D 8 5 := h82.resolve_right z318
                  have z320 : ¬ D 40 2 := fun hq => h73 ⟨z24, z242, hq, z319⟩
                  have z322 : D 40 0 := Classical.byContradiction (mt h259.mpr z318)
                  have z323 : ¬ D 44 2 := fun hq => h76 ⟨z322, hq, z311, z305⟩
                  exact z323 (h261.mpr z320)
                · have z324 : D 36 0 := h38.resolve_left z312
                  have z325 : ¬ D 41 0 := fun hq => h96 ⟨z324, z252, z244, hq, z305, z168⟩
                  have z326 : D 8 5 := h82.resolve_right z325
                  have z327 : ¬ D 40 2 := fun hq => h73 ⟨z24, z242, hq, z326⟩
                  have z331 : D 40 0 := Classical.byContradiction (mt h259.mpr z325)
                  have z332 : ¬ D 44 2 := fun hq => h76 ⟨z331, hq, z311, z305⟩
                  exact z332 (h261.mpr z327)
      · have z333 : D 42 5 := h33.resolve_right z184
        have z334 : ¬ D 43 0 := fun hq => h112 ⟨z183, z333, hq, z172⟩
        have z335 : D 34 3 := h15.resolve_right z334
        have z336 : D 10 2 := Classical.byContradiction (mt h165.mpr z184)
        have z337 : ¬ D 14 1 := fun hq => h0 ⟨z181, z24, hq, z336⟩
        have z340 : D 12 1 := Classical.byContradiction (mt h172.mpr z337)
        have z341 : ¬ D 6 3 := fun hq => h34 ⟨z4, hq, z340, z5⟩
        have z342 : D 14 3 := h149.mpr z341
        have z343 : ¬ D 38 5 := fun hq => h61 ⟨z342, z9, z16, hq⟩
        have z344 : D 6 5 := Classical.byContradiction (mt h151.mpr z343)
        have z346 : ¬ D 38 2 := fun hq => h21 ⟨z161, z32, hq, z344⟩
        have z347 : D 42 3 := h45.resolve_right z346
        exact (show ¬ D 42 3 from fun hq => h242.mp hq z335) z347


open scoped Classical
variable {X : Type*} [Fintype X] {H : Set (Word X)} {T : Word X → Finset X}

lemma has_source (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p) (x : Word X) (i j : X) (ne : i ≠ j) :
    (Free H T x i ∧ Free H T x j) ∨
    (Free H T (F i x) i ∧ Free H T (F i x) j) ∨
    (Free H T (F j x) i ∧ Free H T (F j x) j) ∨
    (Free H T (F j (F i x)) i ∧ Free H T (F j (F i x)) j) := by
  have card : ({i,j} : Finset X).card = 2 := by simp [ne]
  obtain ⟨z,hz,oz,az⟩ := NCProjection.small G p hn ht {i,j} x (by omega) (by omega)
  have alt : z = x ∨ z = F i x ∨ z = F j x ∨ z = F j (F i x) := by
    have off (k : X) (h : k ≠ i) (h' : k ≠ j) := oz k (by simp [h,h'])
    by_cases h : z i = x i <;> by_cases h' : z j = x j
    · left; funext k; by_cases e : k = i
      · rwa [e]
      by_cases e' : k = j
      · rwa [e']
      exact off k e e'
    · right;right;left;funext k
      by_cases e' : k = j
      · rw [e',same]; revert h'; cases z j <;> cases x j <;> decide
      rw [other e']
      by_cases e : k = i
      · rwa [e]
      exact off k e e'
    · right;left;funext k
      by_cases e : k = i
      · rw [e,same]; revert h; cases z i <;> cases x i <;> decide
      rw [other e]
      by_cases e' : k = j
      · rwa [e']
      exact off k e e'
    · right;right;right;funext k
      by_cases e' : k = j
      · rw [e',same,other (Ne.symm ne)]; revert h'; cases z j <;> cases x j <;> decide
      rw [other e']
      by_cases e : k = i
      · rw [e,same]; revert h; cases z i <;> cases x i <;> decide
      rw [other e]
      exact off _ e e'
  have fi : Free H T z i := ⟨hz,az _ (by simp)⟩
  have fj : Free H T z j := ⟨hz,az _ (by simp)⟩
  rcases alt with rfl|rfl|rfl|rfl <;> tauto

lemma flip_edge (G : GoodMap H T) (x : Word X) (i : X) :
    Free H T (F i x) i ↔ ¬Free H T x i :=
  (G.uniqueEdge _ _).trans (by rw [twice]; rfl)

lemma mixed_bad (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p) (x : Word X) (i j : X) (ne : i ≠ j) :
    ¬ (Free H T x i ∧ Free H T (F j x) j ∧
       Free H T (F j (F i x)) i ∧ Free H T (F i x) j) := by
  have h := has_source G p hn ht x i j ne
  have e : Free H T (F j (F i x)) i ↔ ¬Free H T (F j x) i := by
    rw [commute]; exact flip_edge G _ _
  rw [e,flip_edge G (F i x) j,flip_edge G x j,flip_edge G x i] at h
  rw [e,flip_edge G x j]
  tauto

lemma obstruct (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (e : Fin 6 → X) (hinj : Function.Injective e) (W : ℕ → Word X)
    (wf : ∀ x i, W (step x i) = F (e i) (W x))
    (hh : ∀ c ∈ six, W c ∉ H)
    (a : Free H T (W 0) (e 0)) (b : Free H T (W 2) (e 0))
    (v : Free H T (W 0) (e 1) ↔ Free H T (W 1) (e 1)) : False := by
  let D (x : ℕ) (i : Fin 6) := Free H T (W x) (e i)
  refine six_bad D ?_ ?_ ?_ ?_ ?_ ?_ a b v
  · intro x _ i
    dsimp [D]
    rw [wf]
    exact flip_edge G _ _
  · intro x hx i h; exact hh x hx h.1
  · intro x hx i j hij
    dsimp [D]
    rw [wf,wf]
    have h (k : X) := G.edge (F k (W x)) k (by rw [twice]; exact hh x hx)
    exact (G.tournament p hn ht (hh x hx) _ _ (hinj.ne hij)).imp
      (fun u => ⟨(h _).1,u⟩) (fun u => ⟨(h _).1,u⟩)
  · intro x _ i j hij
    dsimp [D]
    rw [wf,wf]
    exact step_ne G _ _ _ (hinj.ne hij)
  · intro x _ i j hij
    dsimp [D]
    simp only [wf]
    exact mixed_bad G p hn ht _ _ _ (hinj.ne hij)
  intro x _ i j k ik jk
  dsimp [D]
  simp only [wf]
  rintro ⟨r,s,t,w,y,z⟩
  exact clash3 G _ _ _ (hinj.ne ik) (hinj.ne jk) _ _ rfl r s t
    (iff_of_true r w) (iff_of_true s y) z

def Period (H : Set (Word X)) (x : Word X) (l i a b : X) :=
  ∀ z, z ∉ H → (∃ m, z = F m (F l x) ∨ z = F m (F l (F i x))) → F b (F a (F i z)) ∉ H

lemma no_parallel (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p) (x : Word X) (i l a b k r : X)
    (per : Period H x l i a b) (ha : F a x ∉ H) (hb : F b (F i x) ∉ H)
    (hk : F k (F l x) ∉ H) (hr : F r (F l (F i x)) ∉ H)
    (inj : Function.Injective (![i,l,a,b,k,r] : Fin 6 → X))
    (f0 : Free H T x i) (f1 : Free H T (F l x) i)
    (eq : Free H T x l ↔ Free H T (F i x) l) : False := by
  let f : Fin 6 → X := ![i,l,a,b,k,r]
  have m := cube_step f inj x
  have z := base f x
  have one : cube f x 1 = F i x := by
    change cube f x (step 0 0) = _
    rw [m,z]; rfl
  have two : cube f x 2 = F l x := by
    change cube f x (step 0 1) = _
    rw [m,z]; rfl
  have three : cube f x 3 = F l (F i x) := by
    change cube f x (step 1 1) = _
    rw [m,one]; rfl
  have four : cube f x 18 = F k (F l x) := by
    change cube f x (step 2 4) = _
    rw [m,two]; rfl
  have five : cube f x 35 = F r (F l (F i x)) := by
    change cube f x (step 3 5) = _
    rw [m,three]; rfl
  refine obstruct G p hn ht f inj (cube f x) m ?_ (by rw [z]; exact f0)
    (by rw [two]; exact f1) (by rw [z,one]; exact eq)
  intro t ht'
  simp only [six,mem_insert,mem_singleton] at ht'
  rcases ht' with rfl|rfl|rfl|rfl|rfl|rfl
  · change cube f x (step 0 2) ∉ H
    rw [m,z]; exact ha
  · change cube f x (step 1 3) ∉ H
    rw [m,one]; exact hb
  · rwa [four]
  · rwa [five]
  · change cube f x (step (step (step 18 0) 2) 3) ∉ H
    rw [m,m,m,four]
    exact per _ hk ⟨k,.inl rfl⟩
  change cube f x (step (step (step 35 0) 2) 3) ∉ H
  rw [m,m,m,five]
  exact per _ hr ⟨r,.inr rfl⟩

lemma diff_pivot (G : GoodMap H T) (w : Word X) (i j k : X)
    (h : F j w ∉ H) (g : F k (F i w) ∉ H) : j ≠ k := by
  rintro rfl
  rw [commute] at g
  exact h (G.edge _ i g).1

def Side (B : Chart X H) (T : Word X → Finset X) (l : X) :=
  ∀ x i, x < 128 → i < 7 →
    (Free H T (F l (B.u x)) (B.f i) ↔
      ¬ ((Free H T (B.u x) (B.f i) ↔ Free H T (B.u x) l) ↔
          Free H T (F (B.f i) (B.u x)) l))

def Regular (B : Chart X H) (l : X) :=
  ∀ x i, x < 128 → i < 7 → B.u x ∈ H → B.u (tick x i) ∈ H →
    ∃ a b : ℕ, a < 7 ∧ b < 7 ∧ B.u (tick x a) ∉ H ∧
      B.u (tick (tick x i) b) ∉ H ∧ Period H (B.u x) l (B.f i) (B.f a) (B.f b)

variable {B : Chart X H} {l : X} {d : ℕ}

set_option maxHeartbeats 1600000 in
lemma rule (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (reg : Regular B l) (ext : ∀ i < 7, B.f i ≠ l)
    (whole : ∀ x < 128, F l (B.u x) ∈ H)
    (x i : ℕ) (hx : x < 128) (hi : i < 7)
    (a : Free H T (B.u x) (B.f i))
    (b : Free H T (F l (B.u x)) (B.f i))
    (eq : Free H T (B.u x) l ↔ Free H T (F (B.f i) (B.u x)) l) : False := by
  have hy := tick_lt hx hi
  have mem : B.u (tick x i) ∈ H := by
    by_contra h
    have r := G.tournament p hn ht h (B.f i) l (ext i hi)
    rw [B.comm x i hx hi,twice,commute] at r
    rcases r with u|u
    · rw [B.comm x i hx hi] at h
      exact h (eq.mp ⟨a.1,u⟩).1
    have v : F (B.f i) (F l (B.u x)) ∈ H := by
      rw [commute,← B.comm x i hx hi]
      exact whole _ hy
    exact (G.uniqueEdge _ _).mp b ⟨v,u⟩
  obtain ⟨j,q,hj,hq,aj,bq,per⟩ := reg _ _ hx hi a.1 mem
  rw [B.comm _ _ hx hj] at aj
  rw [B.comm _ _ hy hq,B.comm _ _ hx hi] at bq
  obtain ⟨k,hk⟩ := G.neighbor _ (whole _ hx)
  obtain ⟨r,hr⟩ := G.neighbor _ (whole _ hy)
  rw [B.comm x i hx hi] at hr
  refine no_parallel G p hn ht _ _ _ _ _ _ _ per aj bq hk hr ?_ a b eq
  have hji : B.f j ≠ B.f i := by
    intro he
    rw [he,← B.comm _ _ hx hi] at aj
    contradiction
  have hqi : B.f q ≠ B.f i := by
    intro he
    rw [he,twice] at bq
    exact bq a.1
  have hjq := diff_pivot G _ _ _ _ aj bq
  have hkr : k ≠ r := by
    rw [commute _ l (B.f i)] at hr
    exact diff_pivot G _ _ _ _ hk hr
  have hkl : k ≠ l := by
    rintro rfl
    rw [twice] at hk
    exact hk a.1
  have hrl : r ≠ l := by
    intro he
    rw [he,twice,← B.comm x i hx hi] at hr
    exact hr mem
  have outer (y t : ℕ) (z : X) (hy' : y < 128) (ht' : t < 7)
      (hz : F z (F l (B.u y)) ∉ H) : B.f t ≠ z := by
    intro he
    rw [← he,commute,← B.comm _ _ hy' ht'] at hz
    exact hz (whole _ (tick_lt hy' ht'))
  rw [← B.comm x i hx hi] at hr
  have ki := outer _ _ _ hx hi hk
  have kj := outer _ _ _ hx hj hk
  have kq := outer _ _ _ hx hq hk
  have ri := outer _ _ _ hy hi hr
  have rj := outer _ _ _ hy hj hr
  have rq := outer _ _ _ hy hq hr
  have il := ext i hi
  have jl := ext j hj
  have ql := ext q hq
  intro u v
  fin_cases u <;> fin_cases v <;> simp <;> grind

lemma case_up (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (reg : Regular B l) (ext : ∀ i < 7, B.f i ≠ l)
    (whole : ∀ x < 128, F l (B.u x) ∈ H)
    (x i : ℕ) (hx : x < 128) (hi : i < 7)
    (a : Free H T (B.u x) (B.f i)) :
    Free H T (F l (B.u x)) (B.f i) ↔
       ¬ (Free H T (B.u x) l ↔ Free H T (F (B.f i) (B.u x)) l) := by
  refine ⟨rule G p hn ht reg ext whole _ _ hx hi a, ?_⟩
  have src := has_source G p hn ht (B.u x) _ _ (ext i hi)
  have sn :
      ¬(Free H T (B.u x) (B.f i) ∧ Free H T (B.u x) l ∧
        Free H T (F l (F (B.f i) (B.u x))) (B.f i) ∧
        Free H T (F l (F (B.f i) (B.u x))) l) :=
    step_ne G _ _ _ (ext i hi)
  have e : Free H T (F l (F (B.f i) (B.u x))) (B.f i) ↔
      ¬Free H T (F l (B.u x)) (B.f i) := by
    rw [commute]; exact flip_edge G _ _
  rw [e,flip_edge G (F (B.f i) (B.u x)) l,flip_edge G _ l,flip_edge G _ (B.f i)] at src
  rw [e,flip_edge G (F (B.f i) (B.u x)) l] at sn
  tauto

lemma side (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (reg : Regular B l) (ext : ∀ i < 7, B.f i ≠ l)
    (whole : ∀ x < 128, F l (B.u x) ∈ H) : Side B T l := by
  intro x i hx hi
  by_cases a : Free H T (B.u x) (B.f i)
  · rw [case_up G p hn ht reg ext whole _ _ hx hi a]
    tauto
  have v : Free H T (B.u (tick x i)) (B.f i) := by
    rw [B.comm _ _ hx hi,flip_edge G]; exact a
  have h := case_up G p hn ht reg ext whole _ _ (tick_lt hx hi) hi v
  rw [B.comm _ _ hx hi,twice,commute _ l (B.f i),flip_edge G] at h
  tauto

lemma per_top (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Side B T l) (ft : fits d) (cov : cover B T d)
    (ext : ∀ i < 7, B.f i ≠ l) (x i : ℕ) (hx : x < 128) (hi : i < 7) :
    upper d x (2^i) (vert B T l x) (vert B T l (tick x i)) = true ↔
      Free H T (F l (B.u x)) (B.f i) := by
  have a := tw x i hx hi
  rw [a,← lower G ft cov x i hx hi,← B.comm x i hx hi,← vert_iff,← vert_iff]
  unfold NCStack.upper
  cases dir d x (2^i) <;> cases vert B T l x <;> cases vert B T l (tick x i) <;> decide

lemma per_across_test (G : GoodMap H T) (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Side B T l) (ft : fits d) (cov : cover B T d)
    (ext : ∀ i < 7, B.f i ≠ l)
    (above : ∀ x < 128, F l (B.u x) ∈ H)
    (x y z w : ℕ) :
    across d x y z w (vert B T l x) (vert B T l y) (vert B T l z) (vert B T l w) = false := by
  rw [← Bool.not_eq_true]
  intro h
  simp only [across,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,Bool.not_eq_true',and_assoc] at h
  obtain ⟨hx,a,b,ne,e,v,t,r,s,c⟩ := h
  obtain ⟨i,hi,ii⟩ := unpack a
  obtain ⟨j,hj,jj⟩ := unpack b
  rw [ii,jj] at ne e
  rw [ii,reach ii] at r
  rw [jj,reach jj] at s
  have hxi := tick_lt hx hi
  have hy : y < 128 := e ▸ tick_lt hxi hj
  have ei := sign r.symm (lower G ft cov x i hx hi) (per_top G p hn ht tw ft cov ext y i hy hi)
  have ej := sign s.symm (lower G ft cov x j hx hj) (per_top G p hn ht tw ft cov ext y j hy hj)
  have eq : F l (B.u y) = F l (F (B.f j) (F (B.f i) (B.u x))) := by
    rw [← B.comm _ _ hx hi,← B.comm _ _ hxi hj]
    exact congrArg (fun n => F l (B.u n)) e.symm
  have ax := (vert_iff _).mp v
  have ay := (up_iff G _).mp t
  rcases c with ⟨c1,c2⟩|⟨c1,c2,c3,c4⟩
  · rw [ii] at c1
    rw [jj] at c2
    exact clash3 G _ _ _ (ext i hi) (ext j hj) _ _ eq
      ((lower G ft cov x i hx hi).mp c1) ((lower G ft cov x j hx hj).mp c2) ax ei ej ay
  · have eq' : tick (tick x i) j = y := e
    rw [reach ii,← eq',match2] at c3
    rw [reach jj,← eq',tick_cancel] at c4
    rw [← eq'] at c2
    have hf := crossfull above x i j hx hi hj ((here ft _ hx).mp c1)
      ((here ft _ (tick_lt hxi hj)).mp c2)
      ((here ft _ (tick_lt hx hj)).mp c3) ((here ft _ hxi).mp c4)
    exact three p hp hn hd ht G.nc _ _ _ _ (B.inj i j hi hj (injPow ne)) (ext i hi)
      hf _ eq ei ej (iff_of_true ax ay)

lemma per_across4_test (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Side B T l) (ft : fits d) (cov : cover B T d)
    (ext : ∀ i < 7, B.f i ≠ l)
    (x y z w t : ℕ) :
    across4 d x y z w t (vert B T l x) (vert B T l y)
      (vert B T l z) (vert B T l w) (vert B T l t) = false := by
  rw [← Bool.not_eq_true]
  intro h
  simp only [across4,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,
    Bool.not_eq_true',and_assoc] at h
  obtain ⟨hx,a,b,c,_,_,_,e,v,u,r,s,h',r',s',t'⟩ := h
  obtain ⟨i,hi,ii⟩ := unpack a
  obtain ⟨j,hj,jj⟩ := unpack b
  obtain ⟨k,hk,kk⟩ := unpack c
  rw [ii,jj,kk] at e
  rw [ii] at r r'
  rw [jj] at s s'
  rw [kk] at h' t'
  rw [reach ii] at r'
  rw [reach jj] at s'
  rw [reach kk] at t'
  have xi := tick_lt hx hi
  have xj := tick_lt xi hj
  have hy : y < 128 := e ▸ tick_lt xj hk
  refine bad4 G _ _ _ _ (ext i hi) (ext j hj) (ext k hk) _ _ ?_
    ((lower G ft cov _ _ hx hi).mp r) ((lower G ft cov _ _ hx hj).mp s)
    ((lower G ft cov _ _ hx hk).mp h') ((vert_iff _).mp v)
    ((per_top G p hn ht tw ft cov ext _ _ hy hi).mp r')
    ((per_top G p hn ht tw ft cov ext _ _ hy hj).mp s')
    ((per_top G p hn ht tw ft cov ext _ _ hy hk).mp t') ((up_iff G _).mp u)
  rw [← B.comm _ _ hx hi,← B.comm _ _ xi hj,← B.comm _ _ xj hk]
  exact congrArg (fun n => F l (B.u n)) e.symm

lemma per_upstairs_test (G : GoodMap H T) (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Side B T l) (ft : fits d) (cov : cover B T d)
    (ext : ∀ i < 7, B.f i ≠ l)
    (above : ∀ x < 128, F l (B.u x) ∈ H)
    (x y u v w a b c : ℕ) :
    upstairs d x y u v w a b c (vert B T l x) (vert B T l y) (vert B T l u)
      (vert B T l v) (vert B T l w) (vert B T l a) (vert B T l b) (vert B T l c) = false := by
  rw [← Bool.not_eq_true]
  intro h
  simp only [upstairs,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,and_assoc] at h
  obtain ⟨hx,pi,pj,pk,ij,ik,_,e,ei,ej,ek,r,s,t⟩ := h
  obtain ⟨i,hi,ii⟩ := unpack pi
  obtain ⟨j,hj,jj⟩ := unpack pj
  obtain ⟨k,hk,kk⟩ := unpack pk
  rw [ii,jj,kk] at e
  rw [ii,jj] at ij
  rw [ii,kk] at ik
  rw [ii] at ei
  rw [jj] at ej
  rw [kk] at ek
  rw [ii,reach ii,← ei] at r
  rw [jj,reach jj,← ej] at s
  rw [kk,reach kk,← ek] at t
  have xi := tick_lt hx hi
  have xj := tick_lt xi hj
  have hy : y < 128 := e ▸ tick_lt xj hk
  have tp := per_top G p hn ht tw ft cov ext
  refine three p hp hn hd ht G.nc _ _ _ _ (B.inj i j hi hj (injPow ij))
    (B.inj i k hi hk (injPow ik)) (upfull above _ _ _ _ hx hi hj hk) _ ?_
    (sign r (tp _ _ hx hi) (tp _ _ hy hi)) (sign s (tp _ _ hx hj) (tp _ _ hy hj))
    (sign t (tp _ _ hx hk) (tp _ _ hy hk))
  have eq : tick (tick (tick x i) j) k = y := e
  rw [← eq,B.comm _ _ xj hk,B.comm _ _ xi hj,B.comm _ _ hx hi,
    commute _ l (B.f k),commute _ l (B.f j),commute _ l (B.f i)]

lemma per_compatible (G : GoodMap H T) (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (tw : Side B T l) (ft : fits d) (cov : cover B T d)
    (ext : ∀ i < 7, B.f i ≠ l)
    (above : ∀ x < 128, F l (B.u x) ∈ H) :
    Compatible d (vert B T l) := by
  refine ⟨?_,per_across_test G p hp hn hd ht tw ft cov ext above,
    per_across4_test G p hn ht tw ft cov ext,per_upstairs_test G p hp hn hd ht tw ft cov ext above⟩
  intro x
  rw [← Bool.not_eq_true]
  intro h
  simp only [single,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact ((here (B := B) ft _ h.1.1).mpr ((vert_iff x).mp h.2).1) h.1.2

def line (i j k : Fin 7) := ((i.val+1) ^^^ (j.val+1)) = k.val+1
instance (i j k : Fin 7) : Decidable (line i j k) := by unfold line; infer_instance

def back (x : ℕ) (i j k : Fin 7) := tick (tick (tick x k) j) i

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 40000 in
lemma fano :
    (∀ i j : Fin 7, i ≠ j → ∃ k, line i j k) ∧
    (∀ x : Fin 128, hole x = false → ∃ i : Fin 7, hole (tick x i) = true) ∧
    (∀ x : Fin 128, x.val ≠ 0 → hole x = true →
      ∃ i j k : Fin 7, line i j k ∧ back x i j k < x.val ∧ hole (back x i j k) = true) := by
  decide +kernel

variable {e : Fin 7 → X}

def Inner (e : Fin 7 → X) (v w : Word X) := ∀ t ∉ Set.range e, w t = v t

def Kernel (H : Set (Word X)) (e : Fin 7 → X) (v : Word X) (l : X) :=
  ∀ i j k, line i j k → ∀ (w : Word X) (r : X), w ∉ H →
    (∀ t ∉ Set.range e, t ≠ l → t ≠ r → w t = v t) →
    F (e k) (F (e j) (F (e i) w)) ∉ H

lemma new_chart (G : GoodMap H T) (ie : Function.Injective e) {v : Word X}
    (hv : v ∉ H) (per : Kernel H e v l) :
    ∃ B : Chart X H, (∀ i < 7, ∃ a : Fin 7, e a = B.f i) ∧ ∀ x, Inner e v (B.u x) := by
  let W := NCAffine.W e v
  have sameW (x : ℕ) : Inner e v (W x) := by
    intro t ht
    have nh : ¬ ∃ i, e i = t ∧ x.testBit i.val = true := by
      rintro ⟨i,hi,_⟩
      exact ht ⟨i,hi⟩
    simp [W,NCAffine.W,nh]
  have wf (x : ℕ) (i : Fin 7) : W (tick x i) = F (e i) (W x) := NCAffine.Wtick e ie v x i
  have code (x : ℕ) (hx : x < 128) (ox : hole x = true) : W x ∉ H := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases z : x = 0
      · subst x
        have t : W 0 = v := by funext a; simp [W,NCAffine.W]
        rwa [t]
      obtain ⟨i,j,k,L,lt,ok⟩ := fano.2.2 ⟨x,hx⟩ z ox
      change back x i j k < x at lt
      have a := per _ _ _ L _ l (ih _ lt (lt_trans lt hx) ok) (fun t ht _ _ => sameW _ t ht)
      rw [← wf,← wf,← wf] at a
      unfold back at a
      rwa [tick_cancel,tick_cancel,tick_cancel] at a
  refine ⟨{u := W, f := fun i => e ⟨i%7,by omega⟩,
           inj := ?_, comm := ?_, code := ?_},?_,sameW⟩
  · intro i j hi hj ne h
    have eq := congrArg Fin.val (ie h)
    simp only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at eq
    exact ne eq
  · intro x i _ hi
    simpa only [Nat.mod_eq_of_lt hi] using wf x ⟨i,hi⟩
  · intro x hx
    refine ⟨code x hx,fun hw => ?_⟩
    by_contra h
    obtain ⟨i,hi⟩ := fano.2.1 ⟨x,hx⟩ (Bool.of_not_eq_true h)
    have miss := code (tick x i) (tick_lt hx i.isLt) hi
    rw [wf] at miss
    exact hw (G.edge _ _ miss).1
  · intro i hi
    exact ⟨⟨i%7,by omega⟩,rfl⟩

lemma pivot (B : Chart X H) (x : ℕ) (hx : x < 128) (a : B.u x ∈ H) :
    ∃ j < 7, B.u (tick x j) ∉ H := by
  obtain ⟨i,hi⟩ := fano.2.1 ⟨x,hx⟩
    (Bool.of_not_eq_true fun h => (B.code _ hx).mp h a)
  exact ⟨i.val,i.isLt,(B.code _ (tick_lt hx i.isLt)).mp hi⟩

lemma above (G : GoodMap H T) (out : ∀ i < 7, B.f i ≠ l) :
    ∀ x < 128, F l (B.u x) ∈ H := by
  intro x hx
  by_contra miss
  obtain ⟨j,hj,om⟩ := pivot B x hx (G.edge _ _ miss).1
  rw [B.comm _ _ hx hj] at om
  exact out _ hj (G.uniq _ om miss)

lemma regular (G : GoodMap H T) {v0 : Word X} (per : Kernel H e v0 l)
    (sub : ∀ i < 7, ∃ a : Fin 7, e a = B.f i)
    (inner : ∀ x, Inner e v0 (B.u x)) : Regular B l := by
  intro x i hx hi a b
  obtain ⟨j,hj,h⟩ := pivot B x hx a
  obtain ⟨k,hk,t⟩ := pivot B (tick x i) (tick_lt hx hi) b
  refine ⟨j,k,hj,hk,h,t,?_⟩
  obtain ⟨u,hu⟩ := sub i hi
  obtain ⟨v,hv⟩ := sub j hj
  have ne : u ≠ v := by
    rintro rfl
    rw [B.comm _ _ hx hj,show B.f j = B.f i from hv.symm.trans hu,← B.comm _ _ hx hi] at h
    exact h b
  obtain ⟨w,hw⟩ := fano.1 u v ne
  have P := per _ _ _ hw
  rw [hu,hv] at P
  rw [B.comm _ _ hx hj] at h
  have hjout (d) (hd : d ∉ Set.range e) : d ≠ B.f j := fun hdj => hd ⟨v,hv.trans hdj.symm⟩
  have hiout (d) (hd : d ∉ Set.range e) : d ≠ B.f i := fun hdi => hd ⟨u,hu.trans hdi.symm⟩
  have z := P _ l h (by
    intro d hd _ _
    rw [other (hjout d hd)]
    exact inner x d hd)
  rw [commute _ (B.f i) (B.f j),twice,← B.comm _ _ hx hi] at z
  rw [B.comm _ _ (tick_lt hx hi) hk] at t
  rw [G.uniq _ t z]
  rintro y hy ⟨m,rfl|rfl⟩
  · apply P _ m hy
    intro d hd dl dm
    rw [other dm,other dl]
    exact inner x d hd
  · apply P _ m hy
    intro d hd dl dm
    rw [other dm,other dl,other (hiout d hd)]
    exact inner x d hd
end NCPeriod
open NCPeriod NCTriple StablePuncture NCStack NCChart NCExtend

theorem no_clash_teaching_seven_face_local_period_obstruction
    {X : Type*} [Fintype X]
    (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ i, (i ∈ T g ∨ i ∈ T h) ∧ g i ≠ h i)
    (e : Fin 7 → X) (inj : Function.Injective e)
    (v : X → Bool) (hv : v ∉ H) (l : X) (hl : ∀ i, e i ≠ l) :
    ∃ i j k : Fin 7, ((i.val+1) ^^^ (j.val+1)) = k.val+1 ∧
      ∃ (w : X → Bool) (r : X), w ∉ H ∧
        (∀ t ∉ Set.range e, t ≠ l → t ≠ r → w t = v t) ∧
        StablePuncture.flip (e k) (StablePuncture.flip (e j) (StablePuncture.flip (e i) w)) ∈ H := by
  classical
  by_contra nh
  have per : Kernel H e v l := by
    intro i j k L w r hw hwr g
    exact nh ⟨i,j,k,L,w,r,hw,hwr,g⟩
  have ed (x : Word X) (k : X) :
      (x ∈ H ∧ k ∉ T x) ↔ ¬ (StablePuncture.flip k x ∈ H ∧ k ∉ T (StablePuncture.flip k x)) := by
    apply no_clash_teaching_edge_saturation p hn H hd T ht hc
    · rw [same]; cases x k <;> decide
    exact fun _ h => (other h x).symm
  have G : GoodMap H T :=
    ⟨no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T ht hc,hc,ed,
     fun x k hx => (ed x k).mpr (fun hh => hx hh.1)⟩
  obtain ⟨B,sub,inner⟩ := new_chart G inj hv per
  obtain ⟨P,ha⟩ := no_clash_teaching_chart_normalization p hn ht G B
  have rg : Regular (B.turn P) l :=
    regular G (e := e) per (fun i hi => sub (P.f i) (P.valid i hi)) (fun x => inner (P.u x))
  have out : ∀ i < 7, (B.turn P).f i ≠ l := by
    intro i hi h
    obtain ⟨a,ha⟩ := sub _ (P.valid i hi)
    exact hl a (ha.trans h)
  have all := above G out
  have key (d) (ft : fits d) (h : cover (B.turn P) T d) :=
    per_compatible G p hp hn hd ht (side G p hn ht rg out all) ft h out all
  rcases ha with h|h|h
  · exact no_clash_teaching_vertical_case_0 _ (key _ allfit.1 h)
  · exact no_clash_teaching_vertical_case_1 _ (key _ allfit.2.1 h)
  · exact no_clash_teaching_vertical_case_2 _ (key _ allfit.2.2 h)
