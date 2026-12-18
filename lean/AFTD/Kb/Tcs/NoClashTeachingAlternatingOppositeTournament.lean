import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingSevenFaceLocalPeriodObstruction
import AFTD.Kb.Tcs.NoClashTeachingCriticalSyndromeSizeLeSeven
import AFTD.Kb.Tcs.NoClashTeachingThreeFaceAllMasks
import AFTD.Kb.Tcs.NoClashTeachingThreeFourFaceSources
import AFTD.Kb.Tcs.NoClashTeachingSyndromeSquareTwist
import AFTD.Kb.Tcs.NoClashTeachingChartNormalization
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode
import AFTD.Kb.Tcs.NoClashTeachingEdgeSaturation
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# no_clash_teaching_alternating_opposite_tournament

Topic: learning   Node: 91d10da66cb0

Provenance: helper lemma. OP-3946, restriction on defective squares in arbitrary perfect codes for no_clash_stable_critical_density_iff_perfect_code_three_or_seven.

At critical density on 2p+1 coordinates, p positive, let a class of Boolean words with size at least (2p+1)/(2p+2) of the cube have a no-clash assignment of at most p teaching coordinates per member. Let omitted words v and w differ exactly at the four distinct axes a,b,c,d in that order. At a word obtained from v by flipping one of these axes, suppose every later axis is absent from its teaching set. At the corresponding single flips of w the membership indicators for later axes, read in the order ab, ac, ad, bc, bd, cd, are then 101101 or 010010.
-/

open Finset StablePuncture NCTriple
namespace NCOrder
open NCExtend NCPeriod NCTwist
local notation "F" => StablePuncture.flip
def pin : Finset ℕ := {0,15,22}
def go (x : ℕ) (i : Fin 5) := x ^^^ (2^i.val)
set_option maxHeartbeats 14000000 in
set_option maxRecDepth 4000 in
lemma logic (D : ℕ → Fin 5 → Prop)
    (edge : ∀ x < 32, ∀ i, D (go x i) i ↔ ¬ D x i)
    (hole : ∀ c ∈ pin, ∀ i, ¬ D c i)
    (tour : ∀ c ∈ pin, ∀ i j, i ≠ j → D (go c i) j ∨ D (go c j) i)
    (square : ∀ x < 32, ∀ i j, i ≠ j →
      ¬(D x i ∧ D x j ∧ D (go (go x i) j) i ∧ D (go (go x i) j) j))
    (mixed : ∀ x < 32, ∀ i j, i ≠ j →
      ¬ (D x i ∧ D (go x j) j ∧ D (go (go x i) j) i ∧ D (go x i) j))
    (triple : ∀ x < 32, ∀ i j k, i ≠ k → j ≠ k →
      ¬ (D x i ∧ D x j ∧ D x k ∧ D (go (go (go x i) j) k) i ∧
        D (go (go (go x i) j) k) j ∧ D (go (go (go x i) j) k) k))
    (s3_0 : ¬ (D 3 0 ∧ D 11 3 ∧ D 19 4 ∧ D 26 0 ∧ D 18 3 ∧ D 10 4))
    (s3_1 : ¬ (D 1 1 ∧ D 3 2 ∧ D 19 4 ∧ D 23 1 ∧ D 21 2 ∧ D 5 4))
    (s5_0 : ¬ (D 5 0 ∧ D 5 3 ∧ D 21 4 ∧ D 28 0 ∧ D 28 3 ∧ D 12 4))
    (s12_1 : ¬ (D 14 1 ∧ D 12 2 ∧ D 12 4 ∧ D 24 1 ∧ D 26 2 ∧ D 26 4))
    (ban0 : ¬ (D 12 1 ∧ D 14 2 ∧ D 6 3 ∧ D 9 2 ∧ D 13 3 ∧ D 3 3))
    (ban1 : ¬ (D 14 1 ∧ D 10 2 ∧ D 14 3 ∧ D 13 2 ∧ D 5 3 ∧ D 11 3))
    (forward : ∀ i j : Fin 5, i < j → j < 4 → D (go 0 i) j) : False := by
  have h0 : D 1 0 ↔ ¬ D 0 0 := edge 0 (by decide) 0
  have h1 : D 2 1 ↔ ¬ D 0 1 := edge 0 (by decide) 1
  have h2 : D 4 2 ↔ ¬ D 0 2 := edge 0 (by decide) 2
  have h3 : D 8 3 ↔ ¬ D 0 3 := edge 0 (by decide) 3
  have h4 : D 16 4 ↔ ¬ D 0 4 := edge 0 (by decide) 4
  have h9 : D 3 0 ↔ ¬ D 2 0 := edge 2 (by decide) 0
  have h10 : D 6 2 ↔ ¬ D 2 2 := edge 2 (by decide) 2
  have h12 : D 18 4 ↔ ¬ D 2 4 := edge 2 (by decide) 4
  have h13 : D 7 2 ↔ ¬ D 3 2 := edge 3 (by decide) 2
  have h14 : D 11 3 ↔ ¬ D 3 3 := edge 3 (by decide) 3
  have h15 : D 19 4 ↔ ¬ D 3 4 := edge 3 (by decide) 4
  have h16 : D 5 0 ↔ ¬ D 4 0 := edge 4 (by decide) 0
  have h17 : D 6 1 ↔ ¬ D 4 1 := edge 4 (by decide) 1
  have h19 : D 20 4 ↔ ¬ D 4 4 := edge 4 (by decide) 4
  have h21 : D 13 3 ↔ ¬ D 5 3 := edge 5 (by decide) 3
  have h22 : D 21 4 ↔ ¬ D 5 4 := edge 5 (by decide) 4
  have h24 : D 14 3 ↔ ¬ D 6 3 := edge 6 (by decide) 3
  have h25 : D 22 4 ↔ ¬ D 6 4 := edge 6 (by decide) 4
  have h26 : D 15 3 ↔ ¬ D 7 3 := edge 7 (by decide) 3
  have h27 : D 23 4 ↔ ¬ D 7 4 := edge 7 (by decide) 4
  have h28 : D 9 0 ↔ ¬ D 8 0 := edge 8 (by decide) 0
  have h29 : D 10 1 ↔ ¬ D 8 1 := edge 8 (by decide) 1
  have h30 : D 12 2 ↔ ¬ D 8 2 := edge 8 (by decide) 2
  have h31 : D 24 4 ↔ ¬ D 8 4 := edge 8 (by decide) 4
  have h32 : D 11 1 ↔ ¬ D 9 1 := edge 9 (by decide) 1
  have h33 : D 13 2 ↔ ¬ D 9 2 := edge 9 (by decide) 2
  have h34 : D 25 4 ↔ ¬ D 9 4 := edge 9 (by decide) 4
  have h35 : D 11 0 ↔ ¬ D 10 0 := edge 10 (by decide) 0
  have h36 : D 14 2 ↔ ¬ D 10 2 := edge 10 (by decide) 2
  have h37 : D 26 4 ↔ ¬ D 10 4 := edge 10 (by decide) 4
  have h38 : D 15 2 ↔ ¬ D 11 2 := edge 11 (by decide) 2
  have h40 : D 13 0 ↔ ¬ D 12 0 := edge 12 (by decide) 0
  have h41 : D 14 1 ↔ ¬ D 12 1 := edge 12 (by decide) 1
  have h42 : D 28 4 ↔ ¬ D 12 4 := edge 12 (by decide) 4
  have h43 : D 15 1 ↔ ¬ D 13 1 := edge 13 (by decide) 1
  have h44 : D 29 4 ↔ ¬ D 13 4 := edge 13 (by decide) 4
  have h45 : D 15 0 ↔ ¬ D 14 0 := edge 14 (by decide) 0
  have h46 : D 30 4 ↔ ¬ D 14 4 := edge 14 (by decide) 4
  have h47 : D 31 4 ↔ ¬ D 15 4 := edge 15 (by decide) 4
  have h48 : D 17 0 ↔ ¬ D 16 0 := edge 16 (by decide) 0
  have h50 : D 20 2 ↔ ¬ D 16 2 := edge 16 (by decide) 2
  have h51 : D 24 3 ↔ ¬ D 16 3 := edge 16 (by decide) 3
  have h53 : D 21 2 ↔ ¬ D 17 2 := edge 17 (by decide) 2
  have h54 : D 25 3 ↔ ¬ D 17 3 := edge 17 (by decide) 3
  have h56 : D 22 2 ↔ ¬ D 18 2 := edge 18 (by decide) 2
  have h57 : D 26 3 ↔ ¬ D 18 3 := edge 18 (by decide) 3
  have h60 : D 21 0 ↔ ¬ D 20 0 := edge 20 (by decide) 0
  have h61 : D 22 1 ↔ ¬ D 20 1 := edge 20 (by decide) 1
  have h62 : D 28 3 ↔ ¬ D 20 3 := edge 20 (by decide) 3
  have h63 : D 23 1 ↔ ¬ D 21 1 := edge 21 (by decide) 1
  have h64 : D 29 3 ↔ ¬ D 21 3 := edge 21 (by decide) 3
  have h65 : D 23 0 ↔ ¬ D 22 0 := edge 22 (by decide) 0
  have h66 : D 30 3 ↔ ¬ D 22 3 := edge 22 (by decide) 3
  have h67 : D 31 3 ↔ ¬ D 23 3 := edge 23 (by decide) 3
  have h68 : D 25 0 ↔ ¬ D 24 0 := edge 24 (by decide) 0
  have h69 : D 26 1 ↔ ¬ D 24 1 := edge 24 (by decide) 1
  have h70 : D 28 2 ↔ ¬ D 24 2 := edge 24 (by decide) 2
  have h71 : D 27 1 ↔ ¬ D 25 1 := edge 25 (by decide) 1
  have h72 : D 29 2 ↔ ¬ D 25 2 := edge 25 (by decide) 2
  have h73 : D 27 0 ↔ ¬ D 26 0 := edge 26 (by decide) 0
  have h74 : D 30 2 ↔ ¬ D 26 2 := edge 26 (by decide) 2
  have h75 : D 31 2 ↔ ¬ D 27 2 := edge 27 (by decide) 2
  have h76 : D 29 0 ↔ ¬ D 28 0 := edge 28 (by decide) 0
  have h77 : D 30 1 ↔ ¬ D 28 1 := edge 28 (by decide) 1
  have h78 : D 31 1 ↔ ¬ D 29 1 := edge 29 (by decide) 1
  have h79 : D 31 0 ↔ ¬ D 30 0 := edge 30 (by decide) 0
  have h80 : ¬ D 0 0 := hole 0 (by decide) 0
  have h81 : ¬ D 0 1 := hole 0 (by decide) 1
  have h82 : ¬ D 0 2 := hole 0 (by decide) 2
  have h83 : ¬ D 0 3 := hole 0 (by decide) 3
  have h84 : ¬ D 0 4 := hole 0 (by decide) 4
  have h85 : D 1 4 ∨ D 16 0 := tour 0 (by decide) 0 4 (by decide)
  have h86 : D 2 4 ∨ D 16 1 := tour 0 (by decide) 1 4 (by decide)
  have h87 : ¬ D 15 0 := hole 15 (by decide) 0
  have h88 : ¬ D 15 1 := hole 15 (by decide) 1
  have h89 : ¬ D 15 2 := hole 15 (by decide) 2
  have h90 : ¬ D 15 3 := hole 15 (by decide) 3
  have h91 : ¬ D 15 4 := hole 15 (by decide) 4
  have h92 : D 13 3 ∨ D 7 1 := tour 15 (by decide) 1 3 (by decide)
  have h93 : D 13 4 ∨ D 31 1 := tour 15 (by decide) 1 4 (by decide)
  have h94 : D 11 3 ∨ D 7 2 := tour 15 (by decide) 2 3 (by decide)
  have h95 : D 11 4 ∨ D 31 2 := tour 15 (by decide) 2 4 (by decide)
  have h96 : ¬ D 22 0 := hole 22 (by decide) 0
  have h97 : ¬ D 22 1 := hole 22 (by decide) 1
  have h98 : ¬ D 22 2 := hole 22 (by decide) 2
  have h99 : ¬ D 22 3 := hole 22 (by decide) 3
  have h100 : ¬ D 22 4 := hole 22 (by decide) 4
  have h101 : D 23 1 ∨ D 20 0 := tour 22 (by decide) 0 1 (by decide)
  have h102 : D 23 2 ∨ D 18 0 := tour 22 (by decide) 0 2 (by decide)
  have h103 : D 18 3 ∨ D 30 2 := tour 22 (by decide) 2 3 (by decide)
  have h104 : D 18 4 ∨ D 6 2 := tour 22 (by decide) 2 4 (by decide)
  have h105 : ¬ (D 1 0 ∧ D 1 1 ∧ D 2 0 ∧ D 2 1) := square 1 (by decide) 0 1 (by decide)
  have h106 : ¬ (D 1 0 ∧ D 1 2 ∧ D 4 0 ∧ D 4 2) := square 1 (by decide) 0 2 (by decide)
  have h107 : ¬ (D 1 0 ∧ D 1 3 ∧ D 8 0 ∧ D 8 3) := square 1 (by decide) 0 3 (by decide)
  have h108 : ¬ (D 1 1 ∧ D 1 2 ∧ D 1 4 ∧ D 23 1 ∧ D 23 2 ∧ D 23 4) := triple 1 (by decide) 1 2 4 (by decide) (by decide)
  have h109 : ¬ (D 2 1 ∧ D 2 2 ∧ D 4 1 ∧ D 4 2) := square 2 (by decide) 1 2 (by decide)
  have h110 : ¬ (D 2 1 ∧ D 2 3 ∧ D 8 1 ∧ D 8 3) := square 2 (by decide) 1 3 (by decide)
  have h111 : ¬ (D 3 0 ∧ D 11 3 ∧ D 10 0 ∧ D 2 3) := mixed 3 (by decide) 0 3 (by decide)
  have h112 : ¬ (D 3 0 ∧ D 11 3 ∧ D 19 4 ∧ D 26 0 ∧ D 18 3 ∧ D 10 4) := s3_0
  have h113 : ¬ (D 1 1 ∧ D 3 2 ∧ D 19 4 ∧ D 23 1 ∧ D 21 2 ∧ D 5 4) := s3_1
  have h114 : ¬ (D 4 2 ∧ D 4 3 ∧ D 8 2 ∧ D 8 3) := square 4 (by decide) 2 3 (by decide)
  have h115 : ¬ (D 4 2 ∧ D 4 4 ∧ D 16 2 ∧ D 16 4) := square 4 (by decide) 2 4 (by decide)
  have h116 : ¬ (D 5 0 ∧ D 5 3 ∧ D 21 4 ∧ D 28 0 ∧ D 28 3 ∧ D 12 4) := s5_0
  have h117 : ¬ (D 6 1 ∧ D 6 4 ∧ D 20 1 ∧ D 20 4) := square 6 (by decide) 1 4 (by decide)
  have h118 : ¬ (D 7 1 ∧ D 7 2 ∧ D 1 1 ∧ D 1 2) := square 7 (by decide) 1 2 (by decide)
  have h119 : ¬ (D 9 0 ∧ D 25 4 ∧ D 24 0 ∧ D 8 4) := mixed 9 (by decide) 0 4 (by decide)
  have h120 : ¬ (D 9 0 ∧ D 9 1 ∧ D 9 4 ∧ D 26 0 ∧ D 26 1 ∧ D 26 4) := triple 9 (by decide) 0 1 4 (by decide) (by decide)
  have h121 : ¬ (D 10 2 ∧ D 26 4 ∧ D 30 2 ∧ D 14 4) := mixed 10 (by decide) 2 4 (by decide)
  have h122 : ¬ (D 11 0 ∧ D 11 2 ∧ D 14 0 ∧ D 14 2) := square 11 (by decide) 0 2 (by decide)
  have h123 : ¬ (D 11 1 ∧ D 11 3 ∧ D 1 1 ∧ D 1 3) := square 11 (by decide) 1 3 (by decide)
  have h124 : ¬ (D 11 0 ∧ D 11 3 ∧ D 11 4 ∧ D 18 0 ∧ D 18 3 ∧ D 18 4) := triple 11 (by decide) 0 3 4 (by decide) (by decide)
  have h125 : ¬ (D 12 0 ∧ D 12 2 ∧ D 9 0 ∧ D 9 2) := square 12 (by decide) 0 2 (by decide)
  have h126 : ¬ (D 12 0 ∧ D 12 4 ∧ D 29 0 ∧ D 29 4) := square 12 (by decide) 0 4 (by decide)
  have h127 : ¬ (D 12 1 ∧ D 12 2 ∧ D 10 1 ∧ D 10 2) := square 12 (by decide) 1 2 (by decide)
  have h128 : ¬ (D 12 0 ∧ D 12 2 ∧ D 12 4 ∧ D 25 0 ∧ D 25 2 ∧ D 25 4) := triple 12 (by decide) 0 2 4 (by decide) (by decide)
  have h129 : ¬ (D 14 1 ∧ D 12 2 ∧ D 12 4 ∧ D 24 1 ∧ D 26 2 ∧ D 26 4) := s12_1
  have h130 : ¬ (D 13 2 ∧ D 13 3 ∧ D 1 2 ∧ D 1 3) := square 13 (by decide) 2 3 (by decide)
  have h131 : ¬ (D 14 0 ∧ D 14 1 ∧ D 13 0 ∧ D 13 1) := square 14 (by decide) 0 1 (by decide)
  have h132 : ¬ (D 14 1 ∧ D 14 4 ∧ D 28 1 ∧ D 28 4) := square 14 (by decide) 1 4 (by decide)
  have h133 : ¬ (D 14 2 ∧ D 14 3 ∧ D 2 2 ∧ D 2 3) := square 14 (by decide) 2 3 (by decide)
  have h134 : ¬ (D 16 3 ∧ D 16 4 ∧ D 8 3 ∧ D 8 4) := square 16 (by decide) 3 4 (by decide)
  have h135 : ¬ (D 17 0 ∧ D 17 2 ∧ D 17 3 ∧ D 28 0 ∧ D 28 2 ∧ D 28 3) := triple 17 (by decide) 0 2 3 (by decide) (by decide)
  have h136 : ¬ (D 18 0 ∧ D 18 4 ∧ D 3 0 ∧ D 3 4) := square 18 (by decide) 0 4 (by decide)
  have h137 : ¬ (D 18 2 ∧ D 18 3 ∧ D 30 2 ∧ D 30 3) := square 18 (by decide) 2 3 (by decide)
  have h138 : ¬ (D 20 0 ∧ D 4 4 ∧ D 5 0 ∧ D 21 4) := mixed 20 (by decide) 0 4 (by decide)
  have h139 : ¬ (D 20 1 ∧ D 20 3 ∧ D 30 1 ∧ D 30 3) := square 20 (by decide) 1 3 (by decide)
  have h140 : ¬ (D 21 0 ∧ D 17 2 ∧ D 16 0 ∧ D 20 2) := mixed 21 (by decide) 0 2 (by decide)
  have h141 : ¬ (D 21 1 ∧ D 5 4 ∧ D 7 1 ∧ D 23 4) := mixed 21 (by decide) 1 4 (by decide)
  have h142 : ¬ (D 23 0 ∧ D 23 1 ∧ D 20 0 ∧ D 20 1) := square 23 (by decide) 0 1 (by decide)
  have h143 : ¬ (D 23 1 ∧ D 31 3 ∧ D 29 1 ∧ D 21 3) := mixed 23 (by decide) 1 3 (by decide)
  have h144 : ¬ (D 23 2 ∧ D 23 4 ∧ D 3 2 ∧ D 3 4) := square 23 (by decide) 2 4 (by decide)
  have h145 : ¬ (D 24 1 ∧ D 24 4 ∧ D 10 1 ∧ D 10 4) := square 24 (by decide) 1 4 (by decide)
  have h146 : ¬ (D 24 2 ∧ D 24 3 ∧ D 20 2 ∧ D 20 3) := square 24 (by decide) 2 3 (by decide)
  have h147 : ¬ (D 24 2 ∧ D 24 4 ∧ D 12 2 ∧ D 12 4) := square 24 (by decide) 2 4 (by decide)
  have h148 : ¬ (D 25 1 ∧ D 29 2 ∧ D 31 1 ∧ D 27 2) := mixed 25 (by decide) 1 2 (by decide)
  have h149 : ¬ (D 25 2 ∧ D 9 4 ∧ D 13 2 ∧ D 29 4) := mixed 25 (by decide) 2 4 (by decide)
  have h150 : ¬ (D 25 3 ∧ D 25 4 ∧ D 1 3 ∧ D 1 4) := square 25 (by decide) 3 4 (by decide)
  have h151 : ¬ (D 26 1 ∧ D 18 3 ∧ D 16 1 ∧ D 24 3) := mixed 26 (by decide) 1 3 (by decide)
  have h152 : ¬ (D 26 3 ∧ D 10 4 ∧ D 2 3 ∧ D 18 4) := mixed 26 (by decide) 3 4 (by decide)
  have h153 : ¬ (D 27 0 ∧ D 31 2 ∧ D 30 0 ∧ D 26 2) := mixed 27 (by decide) 0 2 (by decide)
  have h154 : ¬ (D 27 0 ∧ D 27 1 ∧ D 27 2 ∧ D 28 0 ∧ D 28 1 ∧ D 28 2) := triple 27 (by decide) 0 1 2 (by decide) (by decide)
  have h155 : ¬ (D 28 1 ∧ D 28 2 ∧ D 26 1 ∧ D 26 2) := square 28 (by decide) 1 2 (by decide)
  have h156 : ¬ (D 28 3 ∧ D 28 4 ∧ D 4 3 ∧ D 4 4) := square 28 (by decide) 3 4 (by decide)
  have h157 : ¬ (D 29 3 ∧ D 13 4 ∧ D 5 3 ∧ D 21 4) := mixed 29 (by decide) 3 4 (by decide)
  have h158 : ¬ (D 30 0 ∧ D 30 1 ∧ D 29 0 ∧ D 29 1) := square 30 (by decide) 0 1 (by decide)
  have h159 : ¬ (D 30 0 ∧ D 30 3 ∧ D 23 0 ∧ D 23 3) := square 30 (by decide) 0 3 (by decide)
  have h160 : ¬ (D 30 3 ∧ D 30 4 ∧ D 6 3 ∧ D 6 4) := square 30 (by decide) 3 4 (by decide)
  have h161 : ¬ (D 31 0 ∧ D 31 4 ∧ D 14 0 ∧ D 14 4) := square 31 (by decide) 0 4 (by decide)
  have h162 : ¬ (D 31 1 ∧ D 31 4 ∧ D 13 1 ∧ D 13 4) := square 31 (by decide) 1 4 (by decide)
  have h163 : ¬ (D 31 3 ∧ D 31 4 ∧ D 7 3 ∧ D 7 4) := square 31 (by decide) 3 4 (by decide)
  have h164 : ¬ (D 12 1 ∧ D 14 2 ∧ D 6 3 ∧ D 9 2 ∧ D 13 3 ∧ D 3 3) := ban0
  have h165 : ¬ (D 14 1 ∧ D 10 2 ∧ D 14 3 ∧ D 13 2 ∧ D 5 3 ∧ D 11 3) := ban1
  have z1 : D 1 0 := h0.mpr h80
  have z2 : D 2 1 := h1.mpr h81
  have z3 : D 4 2 := h2.mpr h82
  have z4 : D 8 3 := h3.mpr h83
  have z5 : D 16 4 := h4.mpr h84
  have z6 : D 14 0 := Classical.byContradiction (mt h45.mpr h87)
  have z7 : D 13 1 := Classical.byContradiction (mt h43.mpr h88)
  have z8 : D 11 2 := Classical.byContradiction (mt h38.mpr h89)
  have z9 : D 7 3 := Classical.byContradiction (mt h26.mpr h90)
  have z10 : D 31 4 := h47.mpr h91
  have z11 : D 23 0 := h65.mpr h96
  have z12 : D 20 1 := Classical.byContradiction (mt h61.mpr h97)
  have z13 : D 18 2 := Classical.byContradiction (mt h56.mpr h98)
  have z14 : D 30 3 := h66.mpr h99
  have z15 : D 6 4 := Classical.byContradiction (mt h25.mpr h100)
  have z17 : ¬ D 2 0 := fun hq => h105 ⟨z1, (forward 0 1 (by decide) (by decide)), hq, z2⟩
  have z18 : D 3 0 := h9.mpr z17
  have z20 : ¬ D 4 0 := fun hq => h106 ⟨z1, (forward 0 2 (by decide) (by decide)), hq, z3⟩
  have z21 : D 5 0 := h16.mpr z20
  have z23 : ¬ D 8 0 := fun hq => h107 ⟨z1, (forward 0 3 (by decide) (by decide)), hq, z4⟩
  have z24 : D 9 0 := h28.mpr z23
  have z25 : ¬ D 6 2 := fun hq => h10.mp hq (forward 1 2 (by decide) (by decide))
  have z26 : D 18 4 := h104.resolve_right z25
  have z27 : ¬ D 2 4 := h12.mp z26
  have z28 : D 16 1 := h86.resolve_left z27
  have z30 : ¬ D 4 1 := fun hq => h109 ⟨z2, (forward 1 2 (by decide) (by decide)), hq, z3⟩
  have z31 : D 6 1 := h17.mpr z30
  have z32 : ¬ D 20 4 := fun hq => h117 ⟨z31, z15, z12, hq⟩
  have z33 : D 4 4 := Classical.byContradiction (mt h19.mpr z32)
  have z34 : ¬ D 16 2 := fun hq => h115 ⟨z3, z33, hq, z5⟩
  have z35 : D 20 2 := h50.mpr z34
  have z37 : ¬ D 8 1 := fun hq => h110 ⟨z2, (forward 1 3 (by decide) (by decide)), hq, z4⟩
  have z38 : D 10 1 := h29.mpr z37
  have z40 : ¬ D 8 2 := fun hq => h114 ⟨z3, (forward 2 3 (by decide) (by decide)), hq, z4⟩
  have z41 : D 12 2 := h30.mpr z40
  by_cases z42 : D 11 3
  · have z44 : ¬ D 10 0 := fun hq => h111 ⟨z18, z42, hq, (forward 1 3 (by decide) (by decide))⟩
    have z45 : D 11 0 := h35.mpr z44
    have z46 : ¬ D 14 2 := fun hq => h122 ⟨z45, z8, z6, hq⟩
    have z47 : D 10 2 := Classical.byContradiction (mt h36.mpr z46)
    have z48 : ¬ D 11 1 := fun hq => h123 ⟨hq, z42, (forward 0 1 (by decide) (by decide)), (forward 0 3 (by decide) (by decide))⟩
    have z49 : D 9 1 := Classical.byContradiction (mt h32.mpr z48)
    have z50 : ¬ D 12 1 := fun hq => h127 ⟨hq, z41, z38, z47⟩
    have z51 : D 14 1 := h41.mpr z50
    have z52 : ¬ D 13 0 := fun hq => h131 ⟨z6, z51, hq, z7⟩
    have z53 : D 12 0 := Classical.byContradiction (mt h40.mpr z52)
    have z54 : ¬ D 9 2 := fun hq => h125 ⟨z53, z41, z24, hq⟩
    have z55 : D 13 2 := h33.mpr z54
    have z56 : ¬ D 13 3 := fun hq => h130 ⟨z55, hq, (forward 0 2 (by decide) (by decide)), (forward 0 3 (by decide) (by decide))⟩
    have z57 : D 5 3 := Classical.byContradiction (mt h21.mpr z56)
    have z58 : D 7 1 := h92.resolve_left z56
    have z60 : ¬ D 7 2 := fun hq => h118 ⟨z58, hq, (forward 0 1 (by decide) (by decide)), (forward 0 2 (by decide) (by decide))⟩
    have z61 : D 3 2 := Classical.byContradiction (mt h13.mpr z60)
    have z62 : ¬ D 14 3 := fun hq => h165 ⟨z51, z47, hq, z55, z57, z42⟩
    have z63 : D 6 3 := Classical.byContradiction (mt h24.mpr z62)
    have z64 : ¬ D 30 4 := fun hq => h160 ⟨z14, hq, z63, z15⟩
    have z65 : D 14 4 := Classical.byContradiction (mt h46.mpr z64)
    have z66 : ¬ D 31 0 := fun hq => h161 ⟨hq, z10, z6, z65⟩
    have z67 : D 30 0 := Classical.byContradiction (mt h79.mpr z66)
    have z68 : ¬ D 23 3 := fun hq => h159 ⟨z67, z14, z11, hq⟩
    have z69 : D 31 3 := h67.mpr z68
    have z70 : ¬ D 7 4 := fun hq => h163 ⟨z69, z10, z9, hq⟩
    have z71 : D 23 4 := h27.mpr z70
    by_cases z72 : D 18 3
    · have z74 : ¬ D 30 2 := fun hq => h137 ⟨z13, z72, hq, z14⟩
      have z75 : D 26 2 := Classical.byContradiction (mt h74.mpr z74)
      by_cases z76 : D 23 1
      · have z78 : ¬ D 20 0 := fun hq => h142 ⟨z11, z76, hq, z12⟩
        have z79 : D 21 0 := h60.mpr z78
        by_cases z80 : D 18 0
        · have z82 : ¬ D 11 4 := fun hq => h124 ⟨z45, z42, hq, z80, z72, z26⟩
          have z84 : D 31 2 := h95.resolve_left z82
          have z86 : ¬ D 3 4 := fun hq => h136 ⟨z80, z26, z18, hq⟩
          have z87 : D 19 4 := h15.mpr z86
          have z88 : ¬ D 27 0 := fun hq => h153 ⟨hq, z84, z67, z75⟩
          have z89 : D 26 0 := Classical.byContradiction (mt h73.mpr z88)
          have z90 : ¬ D 10 4 := fun hq => h112 ⟨z18, z42, z87, z89, z72, hq⟩
          have z91 : D 26 4 := h37.mpr z90
          by_cases z92 : D 1 4
          · by_cases z96 : D 12 4
            · have z98 : ¬ D 24 1 := fun hq => h129 ⟨z51, z41, z96, hq, z75, z91⟩
              have z99 : D 26 1 := h69.mpr z98
              have z100 : ¬ D 9 4 := fun hq => h120 ⟨z24, z49, hq, z89, z99, z91⟩
              have z101 : D 25 4 := h34.mpr z100
              have z102 : ¬ D 25 3 := fun hq => h150 ⟨hq, z101, (forward 0 3 (by decide) (by decide)), z92⟩
              have z103 : D 17 3 := Classical.byContradiction (mt h54.mpr z102)
              have z104 : ¬ D 24 3 := fun hq => h151 ⟨z99, z72, z28, hq⟩
              have z105 : D 16 3 := Classical.byContradiction (mt h51.mpr z104)
              have z106 : ¬ D 8 4 := fun hq => h134 ⟨z105, z5, z4, hq⟩
              have z107 : D 24 4 := h31.mpr z106
              have z108 : ¬ D 24 2 := fun hq => h147 ⟨hq, z107, z41, z96⟩
              have z109 : D 28 2 := h70.mpr z108
              have z110 : ¬ D 28 1 := fun hq => h155 ⟨hq, z109, z99, z75⟩
              have z111 : D 30 1 := h77.mpr z110
              have z112 : ¬ D 20 3 := fun hq => h139 ⟨z12, hq, z111, z14⟩
              have z113 : D 28 3 := h62.mpr z112
              by_cases z114 : D 13 4
              · have z116 : ¬ D 31 1 := fun hq => h162 ⟨hq, z10, z7, z114⟩
                have z117 : D 29 1 := Classical.byContradiction (mt h78.mpr z116)
                have z118 : ¬ D 21 3 := fun hq => h143 ⟨z76, z69, z117, hq⟩
                have z119 : D 29 3 := h64.mpr z118
                have z120 : ¬ D 21 4 := fun hq => h157 ⟨z119, z114, z57, hq⟩
                have z121 : D 5 4 := Classical.byContradiction (mt h22.mpr z120)
                have z122 : ¬ D 21 2 := fun hq => h113 ⟨(forward 0 1 (by decide) (by decide)), z61, z87, z76, hq, z121⟩
                have z123 : D 17 2 := Classical.byContradiction (mt h53.mpr z122)
                have z124 : ¬ D 16 0 := fun hq => h140 ⟨z79, z123, hq, z35⟩
                have z125 : D 17 0 := h48.mpr z124
                have z126 : ¬ D 28 0 := fun hq => h135 ⟨z125, z123, z103, hq, z109, z113⟩
                have z127 : D 29 0 := h76.mpr z126
                exact (show ¬ D 30 0 from fun hq => h158 ⟨hq, z111, z127, z117⟩) z67
              · have z128 : D 29 4 := h44.mpr z114
                have z131 : ¬ D 29 0 := fun hq => h126 ⟨z53, z96, hq, z128⟩
                have z132 : D 28 0 := Classical.byContradiction (mt h76.mpr z131)
                have z133 : ¬ D 21 4 := fun hq => h116 ⟨z21, z57, hq, z132, z113, z96⟩
                have z134 : D 5 4 := Classical.byContradiction (mt h22.mpr z133)
                have z135 : ¬ D 21 2 := fun hq => h113 ⟨(forward 0 1 (by decide) (by decide)), z61, z87, z76, hq, z134⟩
                have z136 : D 17 2 := Classical.byContradiction (mt h53.mpr z135)
                have z137 : ¬ D 17 0 := fun hq => h135 ⟨hq, z136, z103, z132, z109, z113⟩
                have z138 : D 16 0 := Classical.byContradiction (mt h48.mpr z137)
                exact (show ¬ D 21 0 from fun hq => h140 ⟨hq, z136, z138, z35⟩) z79
            · have z139 : D 28 4 := h42.mpr z96
              have z140 : ¬ D 28 1 := fun hq => h132 ⟨z51, z65, hq, z139⟩
              have z141 : D 30 1 := h77.mpr z140
              have z142 : ¬ D 20 3 := fun hq => h139 ⟨z12, hq, z141, z14⟩
              have z143 : D 28 3 := h62.mpr z142
              exact (show ¬ D 28 3 from fun hq => h156 ⟨hq, z139, (forward 2 3 (by decide) (by decide)), z33⟩) z143
          · have z145 : D 16 0 := h85.resolve_left z92
            have z147 : ¬ D 17 2 := fun hq => h140 ⟨z79, hq, z145, z35⟩
            have z148 : D 21 2 := h53.mpr z147
            have z149 : ¬ D 5 4 := fun hq => h113 ⟨(forward 0 1 (by decide) (by decide)), z61, z87, z76, z148, hq⟩
            have z150 : D 21 4 := h22.mpr z149
            by_cases z151 : D 13 4
            · have z153 : ¬ D 29 3 := fun hq => h157 ⟨hq, z151, z57, z150⟩
              have z154 : D 21 3 := Classical.byContradiction (mt h64.mpr z153)
              have z155 : ¬ D 29 1 := fun hq => h143 ⟨z76, z69, hq, z154⟩
              have z156 : D 31 1 := h78.mpr z155
              exact (show ¬ D 31 1 from fun hq => h162 ⟨hq, z10, z7, z151⟩) z156
            · have z157 : D 29 4 := h44.mpr z151
              by_cases z160 : D 12 4
              · have z162 : ¬ D 29 0 := fun hq => h126 ⟨z53, z160, hq, z157⟩
                have z163 : D 28 0 := Classical.byContradiction (mt h76.mpr z162)
                have z164 : ¬ D 28 3 := fun hq => h116 ⟨z21, z57, z150, z163, hq, z160⟩
                have z165 : D 20 3 := Classical.byContradiction (mt h62.mpr z164)
                have z166 : ¬ D 24 1 := fun hq => h129 ⟨z51, z41, z160, hq, z75, z91⟩
                have z167 : D 26 1 := h69.mpr z166
                have z170 : ¬ D 30 1 := fun hq => h139 ⟨z12, z165, hq, z14⟩
                have z171 : D 28 1 := Classical.byContradiction (mt h77.mpr z170)
                have z172 : ¬ D 24 3 := fun hq => h151 ⟨z167, z72, z28, hq⟩
                have z173 : D 16 3 := Classical.byContradiction (mt h51.mpr z172)
                have z174 : ¬ D 8 4 := fun hq => h134 ⟨z173, z5, z4, hq⟩
                have z175 : D 24 4 := h31.mpr z174
                have z176 : ¬ D 24 2 := fun hq => h147 ⟨hq, z175, z41, z160⟩
                have z177 : D 28 2 := h70.mpr z176
                exact (show ¬ D 28 1 from fun hq => h155 ⟨hq, z177, z167, z75⟩) z171
              · have z178 : D 28 4 := h42.mpr z160
                have z179 : ¬ D 28 1 := fun hq => h132 ⟨z51, z65, hq, z178⟩
                have z180 : D 30 1 := h77.mpr z179
                have z181 : ¬ D 20 3 := fun hq => h139 ⟨z12, hq, z180, z14⟩
                have z182 : D 28 3 := h62.mpr z181
                exact (show ¬ D 28 3 from fun hq => h156 ⟨hq, z178, (forward 2 3 (by decide) (by decide)), z33⟩) z182
        · have z184 : D 23 2 := h102.resolve_right z80
          have z186 : ¬ D 1 4 := fun hq => h108 ⟨(forward 0 1 (by decide) (by decide)), (forward 0 2 (by decide) (by decide)), hq, z76, z184, z71⟩
          have z188 : D 16 0 := h85.resolve_left z186
          have z190 : ¬ D 17 2 := fun hq => h140 ⟨z79, hq, z188, z35⟩
          have z191 : D 21 2 := h53.mpr z190
          have z192 : ¬ D 3 4 := fun hq => h144 ⟨z184, z71, z61, hq⟩
          have z193 : D 19 4 := h15.mpr z192
          have z194 : ¬ D 5 4 := fun hq => h113 ⟨(forward 0 1 (by decide) (by decide)), z61, z193, z76, z191, hq⟩
          have z195 : D 21 4 := h22.mpr z194
          by_cases z196 : D 13 4
          · have z198 : ¬ D 29 3 := fun hq => h157 ⟨hq, z196, z57, z195⟩
            have z199 : D 21 3 := Classical.byContradiction (mt h64.mpr z198)
            have z200 : ¬ D 29 1 := fun hq => h143 ⟨z76, z69, hq, z199⟩
            have z201 : D 31 1 := h78.mpr z200
            exact (show ¬ D 31 1 from fun hq => h162 ⟨hq, z10, z7, z196⟩) z201
          · have z202 : D 29 4 := h44.mpr z196
            have z203 : D 31 1 := h93.resolve_left z196
            by_cases z205 : D 12 4
            · have z207 : ¬ D 29 0 := fun hq => h126 ⟨z53, z205, hq, z202⟩
              have z208 : D 28 0 := Classical.byContradiction (mt h76.mpr z207)
              have z209 : ¬ D 28 3 := fun hq => h116 ⟨z21, z57, z195, z208, hq, z205⟩
              have z210 : D 20 3 := Classical.byContradiction (mt h62.mpr z209)
              have z211 : ¬ D 30 1 := fun hq => h139 ⟨z12, z210, hq, z14⟩
              have z212 : D 28 1 := Classical.byContradiction (mt h77.mpr z211)
              by_cases z213 : D 26 1
              · have z215 : ¬ D 24 3 := fun hq => h151 ⟨z213, z72, z28, hq⟩
                have z216 : D 16 3 := Classical.byContradiction (mt h51.mpr z215)
                have z217 : ¬ D 8 4 := fun hq => h134 ⟨z216, z5, z4, hq⟩
                have z218 : D 24 4 := h31.mpr z217
                have z219 : ¬ D 24 2 := fun hq => h147 ⟨hq, z218, z41, z205⟩
                have z220 : D 28 2 := h70.mpr z219
                exact (show ¬ D 28 1 from fun hq => h155 ⟨hq, z220, z213, z75⟩) z212
              · have z221 : D 24 1 := Classical.byContradiction (mt h69.mpr z213)
                have z222 : ¬ D 26 4 := fun hq => h129 ⟨z51, z41, z205, z221, z75, hq⟩
                have z223 : D 10 4 := Classical.byContradiction (mt h37.mpr z222)
                have z224 : ¬ D 26 0 := fun hq => h112 ⟨z18, z42, z193, hq, z72, z223⟩
                have z225 : D 27 0 := h73.mpr z224
                have z226 : ¬ D 24 4 := fun hq => h145 ⟨z221, hq, z38, z223⟩
                have z227 : D 8 4 := Classical.byContradiction (mt h31.mpr z226)
                have z228 : ¬ D 16 3 := fun hq => h134 ⟨hq, z5, z4, z227⟩
                have z229 : D 24 3 := h51.mpr z228
                have z230 : ¬ D 24 2 := fun hq => h146 ⟨hq, z229, z35, z210⟩
                have z231 : D 28 2 := h70.mpr z230
                have z232 : ¬ D 31 2 := fun hq => h153 ⟨z225, hq, z67, z75⟩
                have z233 : D 27 2 := Classical.byContradiction (mt h75.mpr z232)
                have z236 : ¬ D 27 1 := fun hq => h154 ⟨z225, hq, z233, z208, z212, z231⟩
                have z237 : D 25 1 := Classical.byContradiction (mt h71.mpr z236)
                have z238 : ¬ D 29 2 := fun hq => h148 ⟨z237, hq, z203, z233⟩
                have z239 : D 25 2 := Classical.byContradiction (mt h72.mpr z238)
                have z240 : ¬ D 9 4 := fun hq => h149 ⟨z239, hq, z55, z202⟩
                have z241 : D 25 4 := h34.mpr z240
                have z242 : ¬ D 24 0 := fun hq => h119 ⟨z24, z241, hq, z227⟩
                have z243 : D 25 0 := h68.mpr z242
                exact (show ¬ D 12 0 from fun hq => h128 ⟨hq, z41, z205, z243, z239, z241⟩) z53
            · have z244 : D 28 4 := h42.mpr z205
              have z245 : ¬ D 28 1 := fun hq => h132 ⟨z51, z65, hq, z244⟩
              have z246 : D 30 1 := h77.mpr z245
              have z247 : ¬ D 20 3 := fun hq => h139 ⟨z12, hq, z246, z14⟩
              have z248 : D 28 3 := h62.mpr z247
              exact (show ¬ D 28 3 from fun hq => h156 ⟨hq, z244, (forward 2 3 (by decide) (by decide)), z33⟩) z248
      · have z249 : D 21 1 := Classical.byContradiction (mt h63.mpr z76)
        have z250 : D 20 0 := h101.resolve_left z76
        have z252 : ¬ D 21 4 := fun hq => h138 ⟨z250, z33, z21, hq⟩
        have z253 : D 5 4 := Classical.byContradiction (mt h22.mpr z252)
        exact (show ¬ D 21 1 from fun hq => h141 ⟨hq, z253, z58, z71⟩) z249
    · have z254 : D 26 3 := h57.mpr z72
      have z255 : D 30 2 := h103.resolve_left z72
      have z257 : ¬ D 26 4 := fun hq => h121 ⟨z47, hq, z255, z65⟩
      have z258 : D 10 4 := Classical.byContradiction (mt h37.mpr z257)
      exact (show ¬ D 26 3 from fun hq => h152 ⟨hq, z258, (forward 1 3 (by decide) (by decide)), z26⟩) z254
  · have z259 : D 3 3 := Classical.byContradiction (mt h14.mpr z42)
    have z260 : D 7 2 := h94.resolve_left z42
    have z262 : ¬ D 7 1 := fun hq => h118 ⟨hq, z260, (forward 0 1 (by decide) (by decide)), (forward 0 2 (by decide) (by decide))⟩
    have z264 : D 13 3 := h92.resolve_right z262
    have z266 : ¬ D 13 2 := fun hq => h130 ⟨hq, z264, (forward 0 2 (by decide) (by decide)), (forward 0 3 (by decide) (by decide))⟩
    have z267 : D 9 2 := Classical.byContradiction (mt h33.mpr z266)
    have z268 : ¬ D 12 0 := fun hq => h125 ⟨hq, z41, z24, z267⟩
    have z269 : D 13 0 := h40.mpr z268
    have z270 : ¬ D 14 1 := fun hq => h131 ⟨z6, hq, z269, z7⟩
    have z271 : D 12 1 := Classical.byContradiction (mt h41.mpr z270)
    have z272 : ¬ D 10 2 := fun hq => h127 ⟨z271, z41, z38, hq⟩
    have z273 : D 14 2 := h36.mpr z272
    have z276 : ¬ D 14 3 := fun hq => h133 ⟨z273, hq, (forward 1 2 (by decide) (by decide)), (forward 1 3 (by decide) (by decide))⟩
    have z277 : D 6 3 := Classical.byContradiction (mt h24.mpr z276)
    exact (show ¬ D 12 1 from fun hq => h164 ⟨hq, z273, z277, z267, z264, z259⟩) z271


open scoped Classical
variable {X : Type*} [Fintype X] {H : Set (Word X)} {T : Word X → Finset X}

noncomputable def block (e : Fin 5 → X) (w : Word X) (m : ℕ) : Word X :=
  fun k => if ∃ i, e i = k ∧ m.testBit i.val = true then !(w k) else w k

lemma start (e : Fin 5 → X) (w : Word X) : block e w 0 = w := by
  funext k
  simp [block]

lemma block_go (e : Fin 5 → X) (he : Function.Injective e) (w : Word X)
    (m : ℕ) (i : Fin 5) :
    block e w (go m i) = StablePuncture.flip (e i) (block e w m) := by
  funext k
  by_cases h : k = e i
  · subst k
    rw [same]
    simp [block,he.eq_iff,go,Nat.testBit_two_pow_self]
    <;> cases m.testBit i.val <;> simp
  rw [other h]
  have iff : (∃ j, e j = k ∧ (go m i).testBit j.val = true) ↔
      (∃ j, e j = k ∧ m.testBit j.val = true) := by
    refine exists_congr (fun j => and_congr_right (fun hj => ?_))
    have ne : i.val ≠ j.val := fun a => h (hj.symm.trans (congrArg e (Fin.ext a.symm)))
    simp [go,Nat.testBit_two_pow_of_ne ne]
  simp only [block,iff]

lemma near2 (G : GoodMap H T) (w : Word X) (hw : w ∉ H) (i j : X)
    (ne : i ≠ j) : F j (F i w) ∈ H := by
  by_contra h
  exact ne (G.uniq (F i w) (i := i) (by rwa [twice]) h)

def close (x : ℕ) := ∃ c : Fin 32, c.val ∈ pin ∧ ∃ i : Fin 5,
  x = go c i ∨ ∃ j : Fin 5, i ≠ j ∧ x = go (go c i) j
instance (x : ℕ) : Decidable (close x) := by unfold close; infer_instance

lemma surround (G : GoodMap H T) {w : Word X} (miss : w ∉ H) (i : X) :
    F i w ∈ H := (G.edge (F i w) i (by rwa [twice])).1

lemma member (G : GoodMap H T) (e : Fin 5 → X) (ie : Function.Injective e)
    (W : ℕ → Word X) (wf : ∀ x i, W (go x i) = F (e i) (W x))
    (miss : ∀ x ∈ pin, W x ∉ H) (x : ℕ) (hx : close x) : W x ∈ H := by
  rcases hx with ⟨u,h,i,rfl|⟨j,ne,rfl⟩⟩
  · rw [wf]; exact surround G (miss _ h) _
  rw [wf,wf]
  exact near2 G _ (miss _ h) _ _ (ie.ne ne)

end NCOrder
open NCOrder NCChart NCTwist NCExtend NCPeriod NCTriple StablePuncture
local notation "F" => StablePuncture.flip
set_option maxHeartbeats 3600000 in
open NCPeriod NCTriple StablePuncture NCStack NCChart NCExtend

theorem no_clash_teaching_alternating_opposite_tournament
    {X : Type*} [Fintype X]
    (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ i, (i ∈ T g ∨ i ∈ T h) ∧ g i ≠ h i)
    (a b c d : X) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (v w : X → Bool) (hv : v ∉ H) (hw : w ∉ H)
    (eq : w = StablePuncture.flip d (StablePuncture.flip a
      (StablePuncture.flip c (StablePuncture.flip b v))))
    (t01 : b ∉ T (StablePuncture.flip a v)) (t02 : c ∉ T (StablePuncture.flip a v))
    (t03 : d ∉ T (StablePuncture.flip a v)) (t12 : c ∉ T (StablePuncture.flip b v))
    (t13 : d ∉ T (StablePuncture.flip b v)) (t23 : d ∉ T (StablePuncture.flip c v)) :
    (b ∈ T (StablePuncture.flip a w) ∧ c ∉ T (StablePuncture.flip a w) ∧
     d ∈ T (StablePuncture.flip a w) ∧ c ∈ T (StablePuncture.flip b w) ∧
     d ∉ T (StablePuncture.flip b w) ∧ d ∈ T (StablePuncture.flip c w)) ∨
    (b ∉ T (StablePuncture.flip a w) ∧ c ∈ T (StablePuncture.flip a w) ∧
     d ∉ T (StablePuncture.flip a w) ∧ c ∉ T (StablePuncture.flip b w) ∧
     d ∈ T (StablePuncture.flip b w) ∧ d ∉ T (StablePuncture.flip c w)) := by
  classical
  have ed (x : Word X) (k : X) :
      (x ∈ H ∧ k ∉ T x) ↔ ¬ (StablePuncture.flip k x ∈ H ∧ k ∉ T (StablePuncture.flip k x)) := by
    apply no_clash_teaching_edge_saturation p hn H hd T ht hc
    · rw [same]; cases x k <;> decide
    exact fun _ h => (other h x).symm
  have G : GoodMap H T :=
    ⟨no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T ht hc,hc,ed,
     fun x k hx => (ed x k).mpr (fun hh => hx hh.1)⟩
  let z := F c (F b v)
  have rev : F a (F d w) = z := by rw [eq,twice,twice]
  obtain ⟨r,hr⟩ := G.neighbor z (near2 G v hv b c bc)
  have rc : r ≠ c := by
    intro h; rw [h] at hr; unfold z at hr; rw [twice] at hr
    exact hr (surround G hv _)
  have rb : r ≠ b := by
    intro h; rw [h] at hr; unfold z at hr; rw [commute _ c b,twice] at hr
    exact hr (surround G hv _)
  have ra : r ≠ a := by
    intro h; rw [h,← rev,twice] at hr
    exact hr (surround G hw _)
  have rd : r ≠ d := by
    intro h; rw [h,← rev,commute _ a d,twice] at hr
    exact hr (surround G hw _)
  let e : Fin 5 → X := ![a,b,c,d,r]
  have ie : Function.Injective e := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [e] <;> grind
  let W := block e v
  have wf (x : ℕ) (i : Fin 5) : W (go x i) = F (e i) (W x) := block_go _ ie _ x i
  have f0 : W 0 = v := start e v
  have f6 : W 6 = z := by
    change W (go (go 0 1) 2) = _
    rw [wf,wf,f0]; rfl
  have f15 : W 15 = w := by
    change W (go (go 6 0) 3) = _
    rw [wf,wf,f6,eq]; rfl
  have miss : ∀ x ∈ pin, W x ∉ H := by
    intro x hx
    simp only [pin,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · rwa [f0]
    · rwa [f15]
    change W (go 6 4) ∉ H
    rw [wf,f6]; exact hr
  let D (x : ℕ) (i : Fin 5) := Free H T (W x) (e i)
  have flipD (x : ℕ) (i : Fin 5) : D (go x i) i ↔ ¬ D x i := by
    dsimp [D]; rw [wf]; exact NCPeriod.flip_edge G _ _
  have M := member G e ie W wf miss
  by_contra refuse
  refine NCOrder.logic D (fun x _ i => flipD x i) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx i h; exact miss x hx h.1
  · intro x hx i j hij
    dsimp [D]; rw [wf,wf]
    have h (k : X) := G.edge (F k (W x)) k (by rw [twice]; exact miss x hx)
    exact (G.tournament p hn ht (miss x hx) _ _ (ie.ne hij)).imp
      (fun u => ⟨(h _).1,u⟩) (fun u => ⟨(h _).1,u⟩)
  · intro x _ i j hij
    dsimp [D]; rw [wf,wf]
    exact NCTwist.step_ne G _ _ _ (ie.ne hij)
  · intro x _ i j hij
    dsimp [D]; simp only [wf]
    exact NCPeriod.mixed_bad G p hn ht _ _ _ (ie.ne hij)
  · intro x _ i j k ik jk
    dsimp [D]; simp only [wf]
    rintro ⟨r0,s,t,y,u,v0⟩
    exact clash3 G _ _ _ (ie.ne ik) (ie.ne jk) _ _ rfl r0 s t
      (iff_of_true r0 y) (iff_of_true s u) v0
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩
    have whole : NCProjection.full H {e 0,e 3,e 4} (W 3) := by
      apply splitFace <;> apply splitFace <;> apply NCExtend.singleton <;>
        (try simp only [← wf]) <;> exact M _ (by decide +kernel)
    apply three p hp hn hd ht hc (W 3) (e 0) (e 3) (e 4) (ie.ne (by decide)) (ie.ne (by decide)) whole (W 26) (by simp only [← wf]; rfl)
    · exact (iff_of_true h0 h3)
    · exact (iff_of_false ((flipD 3 3).mp h1) ((flipD 26 3).mp h4))
    · exact (iff_of_false ((flipD 3 4).mp h2) ((flipD 26 4).mp h5))
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩
    have whole : NCProjection.full H {e 1,e 2,e 4} (W 3) := by
      apply splitFace <;> apply splitFace <;> apply NCExtend.singleton <;>
        (try simp only [← wf]) <;> exact M _ (by decide +kernel)
    apply three p hp hn hd ht hc (W 3) (e 1) (e 2) (e 4) (ie.ne (by decide)) (ie.ne (by decide)) whole (W 21) (by simp only [← wf]; rfl)
    · exact (iff_of_false ((flipD 3 1).mp h0) ((flipD 21 1).mp h3))
    · exact (iff_of_true h1 h4)
    · exact (iff_of_false ((flipD 3 4).mp h2) ((flipD 21 4).mp h5))
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩
    have whole : NCProjection.full H {e 0,e 3,e 4} (W 5) := by
      apply splitFace <;> apply splitFace <;> apply NCExtend.singleton <;>
        (try simp only [← wf]) <;> exact M _ (by decide +kernel)
    apply three p hp hn hd ht hc (W 5) (e 0) (e 3) (e 4) (ie.ne (by decide)) (ie.ne (by decide)) whole (W 28) (by simp only [← wf]; rfl)
    · exact (iff_of_true h0 h3)
    · exact (iff_of_true h1 h4)
    · exact (iff_of_false ((flipD 5 4).mp h2) ((flipD 28 4).mp h5))
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩
    have whole : NCProjection.full H {e 1,e 2,e 4} (W 12) := by
      apply splitFace <;> apply splitFace <;> apply NCExtend.singleton <;>
        (try simp only [← wf]) <;> exact M _ (by decide +kernel)
    apply three p hp hn hd ht hc (W 12) (e 1) (e 2) (e 4) (ie.ne (by decide)) (ie.ne (by decide)) whole (W 26) (by simp only [← wf]; rfl)
    · exact (iff_of_false ((flipD 12 1).mp h0) ((flipD 26 1).mp h3))
    · exact (iff_of_true h1 h4)
    · exact (iff_of_true h2 h5)
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩
    apply refuse
    left
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · have q : ¬D (go 15 0) 1 := (flipD 14 1).mp h0
      dsimp [D] at q; rw [wf,f15] at q
      exact Classical.byContradiction fun ht0 => q ⟨(surround G hw _), ht0⟩
    · have q : D (go 15 0) 2 := h1
      dsimp [D] at q; rw [wf,f15] at q
      exact q.2
    · have q : ¬D (go 15 0) 3 := (flipD 14 3).mp h2
      dsimp [D] at q; rw [wf,f15] at q
      exact Classical.byContradiction fun ht0 => q ⟨(surround G hw _), ht0⟩
    · have q : ¬D (go 15 1) 2 := (flipD 13 2).mp h3
      dsimp [D] at q; rw [wf,f15] at q
      exact Classical.byContradiction fun ht0 => q ⟨(surround G hw _), ht0⟩
    · have q : D (go 15 1) 3 := h4
      dsimp [D] at q; rw [wf,f15] at q
      exact q.2
    · have q : ¬D (go 15 2) 3 := (flipD 11 3).mp h5
      dsimp [D] at q; rw [wf,f15] at q
      exact Classical.byContradiction fun ht0 => q ⟨(surround G hw _), ht0⟩
  · rintro ⟨h0,h1,h2,h3,h4,h5⟩
    apply refuse
    right
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · have q : D (go 15 0) 1 := h0
      dsimp [D] at q; rw [wf,f15] at q
      exact q.2
    · have q : ¬D (go 15 0) 2 := (flipD 14 2).mp h1
      dsimp [D] at q; rw [wf,f15] at q
      exact Classical.byContradiction fun ht0 => q ⟨(surround G hw _), ht0⟩
    · have q : D (go 15 0) 3 := h2
      dsimp [D] at q; rw [wf,f15] at q
      exact q.2
    · have q : D (go 15 1) 2 := h3
      dsimp [D] at q; rw [wf,f15] at q
      exact q.2
    · have q : ¬D (go 15 1) 3 := (flipD 13 3).mp h4
      dsimp [D] at q; rw [wf,f15] at q
      exact Classical.byContradiction fun ht0 => q ⟨(surround G hw _), ht0⟩
    · have q : D (go 15 2) 3 := h5
      dsimp [D] at q; rw [wf,f15] at q
      exact q.2
  intro i j hij hj
  dsimp [D]; rw [wf,f0]
  refine ⟨(surround G hv _),?_⟩
  fin_cases i <;> fin_cases j <;> first | exact t01 | exact t02 | exact t03 | exact t12 | exact t13 | exact t23 | exact absurd hij (by decide) | exact absurd hj (by decide)
