import AFTD.Prelude
import AFTD.Kb.Tcs.NoClashTeachingThreeFourFaceSources
import AFTD.Kb.Tcs.NoClashTeachingEdgeSaturation
import AFTD.Kb.Tcs.NoClashTeachingCriticalDensityOmittedPerfectCode
import AFTD.Kb.Tcs.StableCompressionPunctureSaturation
import AFTD.Kb.Tcs.StableCompressionPuncturesPerfectCode

/-!
# no_clash_teaching_syndrome_square_twist

Topic: learning   Node: 1984f8dcfa20

Provenance: original. Related work: OP-3946, related to arXiv:2205.02792 Open Problem 3 and arXiv:2612.23478 Lemma 39. Partial structural obstruction for the syndrome case.

Let X be finite with n = 2p+1 elements, p positive. Let H be a class of Boolean words on X with (n+1)|H| at least n times 2^n. Suppose T assigns every word a set of coordinates, at most p on each member of H, such that each pair of distinct members of H differs at some coordinate in the union of the two assigned sets. Let A be an additive abelian group where z+z=0 for all z. Let L label the coordinates bijectively by the nonzero elements of A. Let σ assign an element of A to every word, increasing by L(i) upon flipping coordinate i, with H precisely the words of nonzero σ. Suppose w belongs to H and distinct i,j lie outside T(w). Of the two possibilities, that the word obtained by flipping i in w belongs to H and does not mark j in its assigned set, or that the word obtained by flipping j in w belongs to H and does not mark i in its assigned set, exactly one holds.
-/

open Finset StablePuncture NCTriple
namespace NCTwist
def zone : Finset ℕ := {4, 9, 18, 35, 31, 46, 53}
def step (x : ℕ) (i : Fin 6) : ℕ := x ^^^ 2 ^ i.val

set_option maxHeartbeats 6500000 in
set_option maxRecDepth 4000 in
lemma obstruction (D : ℕ → Fin 6 → Prop)
    (edge : ∀ x < 64, ∀ i, D (step x i) i ↔ ¬ D x i)
    (hole : ∀ c ∈ zone, ∀ i, ¬ D c i)
    (tour : ∀ c ∈ zone, ∀ i j, i ≠ j → D (step c i) j ∨ D (step c j) i)
    (square : ∀ x < 64, ∀ i j, i ≠ j →
      ¬(D x i ∧ D x j ∧ D (step (step x i) j) i ∧ D (step (step x i) j) j))
    (a : D 0 0) (b : D 0 1) (c : D 1 1) (d : D 2 0) : False := by
  have h0 : ¬(D 11 2 ∧ D 11 5 ∧ D 47 2 ∧ D 47 5) := square 11 (by decide) 2 5 (by decide)
  have h1 : D 29 4 ∨ D 15 1 := tour 31 (by decide) 1 4 (by decide)
  have h2 : ¬(D 21 4 ∧ D 21 5 ∧ D 37 4 ∧ D 37 5) := square 21 (by decide) 4 5 (by decide)
  have h3 : ¬(D 21 0 ∧ D 21 1 ∧ D 22 0 ∧ D 22 1) := square 21 (by decide) 0 1 (by decide)
  have h4 : ¬(D 5 0 ∧ D 5 5 ∧ D 36 0 ∧ D 36 5) := square 5 (by decide) 0 5 (by decide)
  have h5 : ¬(D 6 1 ∧ D 6 3 ∧ D 12 1 ∧ D 12 3) := square 6 (by decide) 1 3 (by decide)
  have h6 : ¬(D 5 0 ∧ D 5 4 ∧ D 20 0 ∧ D 20 4) := square 5 (by decide) 0 4 (by decide)
  have h7 : ¬(D 39 2 ∧ D 39 3 ∧ D 43 2 ∧ D 43 3) := square 39 (by decide) 2 3 (by decide)
  have h8 : D 30 4 ∨ D 15 0 := tour 31 (by decide) 0 4 (by decide)
  have h9 : ¬(D 39 2 ∧ D 39 5 ∧ D 3 2 ∧ D 3 5) := square 39 (by decide) 2 5 (by decide)
  have h10 : ¬(D 11 1 ∧ D 11 2 ∧ D 13 1 ∧ D 13 2) := square 11 (by decide) 1 2 (by decide)
  have h11 : ¬(D 7 0 ∧ D 7 3 ∧ D 14 0 ∧ D 14 3) := square 7 (by decide) 0 3 (by decide)
  have h12 : ¬(D 7 1 ∧ D 7 4 ∧ D 21 1 ∧ D 21 4) := square 7 (by decide) 1 4 (by decide)
  have h13 : ¬(D 33 1 ∧ D 33 3 ∧ D 43 1 ∧ D 43 3) := square 33 (by decide) 1 3 (by decide)
  have h14 : ¬(D 37 0 ∧ D 37 1 ∧ D 38 0 ∧ D 38 1) := square 37 (by decide) 0 1 (by decide)
  have h15 : D 19 2 ∨ D 22 0 := tour 18 (by decide) 0 2 (by decide)
  have h16 : ¬(D 12 3 ∧ D 12 5 ∧ D 36 3 ∧ D 36 5) := square 12 (by decide) 3 5 (by decide)
  have h17 : ¬(D 7 3 ∧ D 7 5 ∧ D 47 3 ∧ D 47 5) := square 7 (by decide) 3 5 (by decide)
  have h18 : ¬(D 43 3 ∧ D 43 5 ∧ D 3 3 ∧ D 3 5) := square 43 (by decide) 3 5 (by decide)
  have h19 : D 11 2 ∨ D 13 1 := tour 9 (by decide) 1 2 (by decide)
  have h20 : ¬(D 11 1 ∧ D 11 3 ∧ D 1 1 ∧ D 1 3) := square 11 (by decide) 1 3 (by decide)
  have h21 : ¬(D 13 0 ∧ D 13 1 ∧ D 14 0 ∧ D 14 1) := square 13 (by decide) 0 1 (by decide)
  have h22 : D 23 4 ∨ D 15 3 := tour 31 (by decide) 3 4 (by decide)
  have h23 : ¬(D 1 1 ∧ D 1 2 ∧ D 7 1 ∧ D 7 2) := square 1 (by decide) 1 2 (by decide)
  have h24 : ¬(D 19 0 ∧ D 19 5 ∧ D 50 0 ∧ D 50 5) := square 19 (by decide) 0 5 (by decide)
  have h25 : ¬(D 7 0 ∧ D 7 5 ∧ D 38 0 ∧ D 38 5) := square 7 (by decide) 0 5 (by decide)
  have h26 : D 16 4 ∨ D 2 1 := tour 18 (by decide) 1 4 (by decide)
  have h27 : ¬(D 39 0 ∧ D 39 4 ∧ D 54 0 ∧ D 54 4) := square 39 (by decide) 0 4 (by decide)
  have h28 : ¬(D 36 1 ∧ D 36 4 ∧ D 54 1 ∧ D 54 4) := square 36 (by decide) 1 4 (by decide)
  have h29 : ¬(D 38 1 ∧ D 38 3 ∧ D 44 1 ∧ D 44 3) := square 38 (by decide) 1 3 (by decide)
  have h30 : ¬(D 19 0 ∧ D 19 2 ∧ D 22 0 ∧ D 22 2) := square 19 (by decide) 0 2 (by decide)
  have h31 : ¬(D 22 2 ∧ D 22 4 ∧ D 2 2 ∧ D 2 4) := square 22 (by decide) 2 4 (by decide)
  have h32 : D 29 3 ∨ D 23 1 := tour 31 (by decide) 1 3 (by decide)
  have h33 : D 13 5 ∨ D 41 2 := tour 9 (by decide) 2 5 (by decide)
  have h34 : ¬(D 51 4 ∧ D 51 5 ∧ D 3 4 ∧ D 3 5) := square 51 (by decide) 4 5 (by decide)
  have h35 : D 27 4 ∨ D 15 2 := tour 31 (by decide) 2 4 (by decide)
  have h36 : ¬(D 3 2 ∧ D 3 3 ∧ D 15 2 ∧ D 15 3) := square 3 (by decide) 2 3 (by decide)
  have h37 : ¬(D 5 1 ∧ D 5 4 ∧ D 23 1 ∧ D 23 4) := square 5 (by decide) 1 4 (by decide)
  have h38 : ¬(D 3 2 ∧ D 3 4 ∧ D 23 2 ∧ D 23 4) := square 3 (by decide) 2 4 (by decide)
  have h39 : ¬(D 34 0 ∧ D 34 4 ∧ D 51 0 ∧ D 51 4) := square 34 (by decide) 0 4 (by decide)
  have h40 : ¬(D 5 0 ∧ D 5 1 ∧ D 6 0 ∧ D 6 1) := square 5 (by decide) 0 1 (by decide)
  have h41 : ¬(D 6 1 ∧ D 6 2 ∧ D 0 1 ∧ D 0 2) := square 6 (by decide) 1 2 (by decide)
  have h42 : ¬(D 6 3 ∧ D 6 4 ∧ D 30 3 ∧ D 30 4) := square 6 (by decide) 3 4 (by decide)
  have h43 : ¬(D 22 0 ∧ D 22 5 ∧ D 55 0 ∧ D 55 5) := square 22 (by decide) 0 5 (by decide)
  have h44 : D 0 4 ∨ D 20 2 := tour 4 (by decide) 2 4 (by decide)
  have h45 : D 16 2 ∨ D 22 1 := tour 18 (by decide) 1 2 (by decide)
  have h46 : ¬(D 5 3 ∧ D 5 4 ∧ D 29 3 ∧ D 29 4) := square 5 (by decide) 3 4 (by decide)
  have h47 : ¬(D 6 1 ∧ D 6 5 ∧ D 36 1 ∧ D 36 5) := square 6 (by decide) 1 5 (by decide)
  have h48 : D 6 5 ∨ D 36 1 := tour 4 (by decide) 1 5 (by decide)
  have h49 : D 47 3 ∨ D 38 0 := tour 46 (by decide) 0 3 (by decide)
  have h50 : ¬(D 7 4 ∧ D 7 5 ∧ D 55 4 ∧ D 55 5) := square 7 (by decide) 4 5 (by decide)
  have h51 : ¬(D 19 0 ∧ D 19 4 ∧ D 2 0 ∧ D 2 4) := square 19 (by decide) 0 4 (by decide)
  have h52 : ¬(D 13 1 ∧ D 13 5 ∧ D 47 1 ∧ D 47 5) := square 13 (by decide) 1 5 (by decide)
  have h53 : ¬(D 38 2 ∧ D 38 4 ∧ D 50 2 ∧ D 50 4) := square 38 (by decide) 2 4 (by decide)
  have h54 : D 22 5 ∨ D 50 2 := tour 18 (by decide) 2 5 (by decide)
  have h55 : D 55 4 ∨ D 37 1 := tour 53 (by decide) 1 4 (by decide)
  have h56 : D 5 1 ∨ D 6 0 := tour 4 (by decide) 0 1 (by decide)
  have h57 : ¬(D 33 1 ∧ D 33 2 ∧ D 39 1 ∧ D 39 2) := square 33 (by decide) 1 2 (by decide)
  have h58 : ¬(D 6 0 ∧ D 6 4 ∧ D 23 0 ∧ D 23 4) := square 6 (by decide) 0 4 (by decide)
  have h59 : D 27 3 ∨ D 23 2 := tour 31 (by decide) 2 3 (by decide)
  have h60 : D 47 5 ∨ D 14 0 := tour 46 (by decide) 0 5 (by decide)
  have h61 : ¬(D 7 1 ∧ D 7 5 ∧ D 37 1 ∧ D 37 5) := square 7 (by decide) 1 5 (by decide)
  have h62 : D 52 1 ∨ D 55 0 := tour 53 (by decide) 0 1 (by decide)
  have h63 : D 30 3 ∨ D 23 0 := tour 31 (by decide) 0 3 (by decide)
  have h64 : ¬(D 13 2 ∧ D 13 3 ∧ D 1 2 ∧ D 1 3) := square 13 (by decide) 2 3 (by decide)
  have h65 : ¬(D 2 0 ∧ D 2 2 ∧ D 7 0 ∧ D 7 2) := square 2 (by decide) 0 2 (by decide)
  have h66 : ¬(D 38 0 ∧ D 38 3 ∧ D 47 0 ∧ D 47 3) := square 38 (by decide) 0 3 (by decide)
  have h67 : ¬(D 5 0 ∧ D 5 2 ∧ D 0 0 ∧ D 0 2) := square 5 (by decide) 0 2 (by decide)
  have h68 : ¬(D 11 1 ∧ D 11 5 ∧ D 41 1 ∧ D 41 5) := square 11 (by decide) 1 5 (by decide)
  have h69 : ¬(D 3 3 ∧ D 3 4 ∧ D 27 3 ∧ D 27 4) := square 3 (by decide) 3 4 (by decide)
  have h70 : ¬(D 5 1 ∧ D 5 3 ∧ D 15 1 ∧ D 15 3) := square 5 (by decide) 1 3 (by decide)
  have h71 : D 55 5 ∨ D 21 1 := tour 53 (by decide) 1 5 (by decide)
  have h72 : ¬(D 6 4 ∧ D 6 5 ∧ D 54 4 ∧ D 54 5) := square 6 (by decide) 4 5 (by decide)
  have h73 : ¬(D 20 4 ∧ D 20 5 ∧ D 36 4 ∧ D 36 5) := square 20 (by decide) 4 5 (by decide)
  have h74 : ¬(D 22 1 ∧ D 22 5 ∧ D 52 1 ∧ D 52 5) := square 22 (by decide) 1 5 (by decide)
  have h75 : ¬(D 52 0 ∧ D 52 1 ∧ D 55 0 ∧ D 55 1) := square 52 (by decide) 0 1 (by decide)
  have h76 : ¬(D 37 0 ∧ D 37 4 ∧ D 52 0 ∧ D 52 4) := square 37 (by decide) 0 4 (by decide)
  have h77 : ¬(D 5 3 ∧ D 5 5 ∧ D 45 3 ∧ D 45 5) := square 5 (by decide) 3 5 (by decide)
  have h78 : ¬(D 5 0 ∧ D 5 3 ∧ D 12 0 ∧ D 12 3) := square 5 (by decide) 0 3 (by decide)
  have h79 : D 47 1 ∨ D 44 0 := tour 46 (by decide) 0 1 (by decide)
  have h80 : ¬(D 37 2 ∧ D 37 3 ∧ D 41 2 ∧ D 41 3) := square 37 (by decide) 2 3 (by decide)
  have h81 : ¬(D 38 3 ∧ D 38 5 ∧ D 14 3 ∧ D 14 5) := square 38 (by decide) 3 5 (by decide)
  have h82 : ¬(D 34 0 ∧ D 34 2 ∧ D 39 0 ∧ D 39 2) := square 34 (by decide) 0 2 (by decide)
  have h83 : ¬(D 13 0 ∧ D 13 5 ∧ D 44 0 ∧ D 44 5) := square 13 (by decide) 0 5 (by decide)
  have h84 : ¬ D 53 4 := hole 53 (by decide) 4
  have h85 : ¬ D 53 5 := hole 53 (by decide) 5
  have h86 : ¬ D 4 0 := hole 4 (by decide) 0
  have h87 : ¬ D 4 5 := hole 4 (by decide) 5
  have h88 : ¬ D 4 1 := hole 4 (by decide) 1
  have h89 : ¬ D 4 3 := hole 4 (by decide) 3
  have h90 : ¬ D 4 4 := hole 4 (by decide) 4
  have h91 : ¬ D 35 2 := hole 35 (by decide) 2
  have h92 : ¬ D 35 3 := hole 35 (by decide) 3
  have h93 : ¬ D 35 5 := hole 35 (by decide) 5
  have h94 : ¬ D 9 1 := hole 9 (by decide) 1
  have h95 : ¬ D 9 2 := hole 9 (by decide) 2
  have h96 : ¬ D 35 1 := hole 35 (by decide) 1
  have h97 : ¬ D 9 3 := hole 9 (by decide) 3
  have h98 : ¬ D 53 0 := hole 53 (by decide) 0
  have h99 : ¬ D 18 0 := hole 18 (by decide) 0
  have h100 : ¬ D 18 5 := hole 18 (by decide) 5
  have h101 : ¬ D 46 1 := hole 46 (by decide) 1
  have h102 : ¬ D 46 3 := hole 46 (by decide) 3
  have h103 : ¬ D 18 2 := hole 18 (by decide) 2
  have h104 : ¬ D 18 4 := hole 18 (by decide) 4
  have h105 : ¬ D 53 1 := hole 53 (by decide) 1
  have h106 : ¬ D 35 4 := hole 35 (by decide) 4
  have h107 : ¬ D 35 0 := hole 35 (by decide) 0
  have h108 : ¬ D 4 2 := hole 4 (by decide) 2
  have h109 : ¬ D 46 0 := hole 46 (by decide) 0
  have h110 : ¬ D 9 5 := hole 9 (by decide) 5
  have h111 : ¬ D 46 5 := hole 46 (by decide) 5
  have h112 : D 47 2 ↔ ¬ D 43 2 := edge 43 (by decide) 2
  have h115 : D 15 1 ↔ ¬ D 13 1 := edge 13 (by decide) 1
  have h116 : D 21 4 ↔ ¬ D 5 4 := edge 5 (by decide) 4
  have h117 : D 37 5 ↔ ¬ D 5 5 := edge 5 (by decide) 5
  have h118 : D 21 0 ↔ ¬ D 20 0 := edge 20 (by decide) 0
  have h120 : D 5 0 ↔ ¬ D 4 0 := edge 4 (by decide) 0
  have h121 : D 36 5 ↔ ¬ D 4 5 := edge 4 (by decide) 5
  have h122 : D 6 1 ↔ ¬ D 4 1 := edge 4 (by decide) 1
  have h123 : D 12 3 ↔ ¬ D 4 3 := edge 4 (by decide) 3
  have h124 : D 20 4 ↔ ¬ D 4 4 := edge 4 (by decide) 4
  have h125 : D 39 2 ↔ ¬ D 35 2 := edge 35 (by decide) 2
  have h126 : D 43 3 ↔ ¬ D 35 3 := edge 35 (by decide) 3
  have h128 : D 15 0 ↔ ¬ D 14 0 := edge 14 (by decide) 0
  have h129 : D 39 5 ↔ ¬ D 7 5 := edge 7 (by decide) 5
  have h130 : D 11 1 ↔ ¬ D 9 1 := edge 9 (by decide) 1
  have h131 : D 13 2 ↔ ¬ D 9 2 := edge 9 (by decide) 2
  have h132 : D 7 0 ↔ ¬ D 6 0 := edge 6 (by decide) 0
  have h133 : D 14 3 ↔ ¬ D 6 3 := edge 6 (by decide) 3
  have h134 : D 7 1 ↔ ¬ D 5 1 := edge 5 (by decide) 1
  have h135 : D 43 1 ↔ ¬ D 41 1 := edge 41 (by decide) 1
  have h136 : D 37 0 ↔ ¬ D 36 0 := edge 36 (by decide) 0
  have h137 : D 38 1 ↔ ¬ D 36 1 := edge 36 (by decide) 1
  have h138 : D 47 3 ↔ ¬ D 39 3 := edge 39 (by decide) 3
  have h139 : D 43 5 ↔ ¬ D 11 5 := edge 11 (by decide) 5
  have h140 : D 11 3 ↔ ¬ D 3 3 := edge 3 (by decide) 3
  have h141 : D 13 0 ↔ ¬ D 12 0 := edge 12 (by decide) 0
  have h142 : D 14 1 ↔ ¬ D 12 1 := edge 12 (by decide) 1
  have h143 : D 23 4 ↔ ¬ D 7 4 := edge 7 (by decide) 4
  have h144 : D 15 3 ↔ ¬ D 7 3 := edge 7 (by decide) 3
  have h145 : D 7 2 ↔ ¬ D 3 2 := edge 3 (by decide) 2
  have h146 : D 19 0 ↔ ¬ D 18 0 := edge 18 (by decide) 0
  have h147 : D 50 5 ↔ ¬ D 18 5 := edge 18 (by decide) 5
  have h148 : D 38 5 ↔ ¬ D 6 5 := edge 6 (by decide) 5
  have h149 : D 16 4 ↔ ¬ D 0 4 := edge 0 (by decide) 4
  have h150 : D 2 1 ↔ ¬ D 0 1 := edge 0 (by decide) 1
  have h151 : D 39 0 ↔ ¬ D 38 0 := edge 38 (by decide) 0
  have h152 : D 54 4 ↔ ¬ D 38 4 := edge 38 (by decide) 4
  have h153 : D 54 1 ↔ ¬ D 52 1 := edge 52 (by decide) 1
  have h154 : D 44 3 ↔ ¬ D 36 3 := edge 36 (by decide) 3
  have h155 : D 22 2 ↔ ¬ D 18 2 := edge 18 (by decide) 2
  have h156 : D 22 4 ↔ ¬ D 6 4 := edge 6 (by decide) 4
  have h159 : D 51 4 ↔ ¬ D 35 4 := edge 35 (by decide) 4
  have h160 : D 51 5 ↔ ¬ D 19 5 := edge 19 (by decide) 5
  have h162 : D 15 2 ↔ ¬ D 11 2 := edge 11 (by decide) 2
  have h163 : D 23 2 ↔ ¬ D 19 2 := edge 19 (by decide) 2
  have h164 : D 51 0 ↔ ¬ D 50 0 := edge 50 (by decide) 0
  have h165 : D 6 2 ↔ ¬ D 2 2 := edge 2 (by decide) 2
  have h167 : D 55 0 ↔ ¬ D 54 0 := edge 54 (by decide) 0
  have h169 : D 20 2 ↔ ¬ D 16 2 := edge 16 (by decide) 2
  have h170 : D 55 4 ↔ ¬ D 39 4 := edge 39 (by decide) 4
  have h171 : D 19 4 ↔ ¬ D 3 4 := edge 3 (by decide) 4
  have h173 : D 38 2 ↔ ¬ D 34 2 := edge 34 (by decide) 2
  have h174 : D 50 4 ↔ ¬ D 34 4 := edge 34 (by decide) 4
  have h175 : D 39 1 ↔ ¬ D 37 1 := edge 37 (by decide) 1
  have h176 : D 23 0 ↔ ¬ D 22 0 := edge 22 (by decide) 0
  have h178 : D 13 3 ↔ ¬ D 5 3 := edge 5 (by decide) 3
  have h179 : D 47 0 ↔ ¬ D 46 0 := edge 46 (by decide) 0
  have h180 : D 5 2 ↔ ¬ D 1 2 := edge 1 (by decide) 2
  have h181 : D 41 5 ↔ ¬ D 9 5 := edge 9 (by decide) 5
  have h182 : D 54 5 ↔ ¬ D 22 5 := edge 22 (by decide) 5
  have h183 : D 52 5 ↔ ¬ D 20 5 := edge 20 (by decide) 5
  have h184 : D 55 1 ↔ ¬ D 53 1 := edge 53 (by decide) 1
  have h185 : D 52 4 ↔ ¬ D 36 4 := edge 36 (by decide) 4
  have h186 : D 45 3 ↔ ¬ D 37 3 := edge 37 (by decide) 3
  have h187 : D 45 5 ↔ ¬ D 13 5 := edge 13 (by decide) 5
  have h188 : D 37 2 ↔ ¬ D 33 2 := edge 33 (by decide) 2
  have h189 : D 41 3 ↔ ¬ D 33 3 := edge 33 (by decide) 3
  have h190 : D 44 5 ↔ ¬ D 12 5 := edge 12 (by decide) 5
  have h191 : D 53 4 ↔ ¬ D 37 4 := edge 37 (by decide) 4
  have h192 : D 53 5 ↔ ¬ D 21 5 := edge 21 (by decide) 5
  have h193 : D 35 5 ↔ ¬ D 3 5 := edge 3 (by decide) 5
  have h194 : D 35 1 ↔ ¬ D 33 1 := edge 33 (by decide) 1
  have h195 : D 9 3 ↔ ¬ D 1 3 := edge 1 (by decide) 3
  have h196 : D 53 0 ↔ ¬ D 52 0 := edge 52 (by decide) 0
  have h197 : D 46 1 ↔ ¬ D 44 1 := edge 44 (by decide) 1
  have h198 : D 46 3 ↔ ¬ D 38 3 := edge 38 (by decide) 3
  have h199 : D 18 4 ↔ ¬ D 2 4 := edge 2 (by decide) 4
  have h200 : D 35 0 ↔ ¬ D 34 0 := edge 34 (by decide) 0
  have h201 : D 4 2 ↔ ¬ D 0 2 := edge 0 (by decide) 2
  have h202 : D 46 5 ↔ ¬ D 14 5 := edge 14 (by decide) 5
  have z1 : D 5 0 := h120.mpr h86
  have z2 : D 36 5 := h121.mpr h87
  have z3 : D 6 1 := h122.mpr h88
  have z4 : D 12 3 := h123.mpr h89
  have z5 : D 20 4 := h124.mpr h90
  have z6 : D 39 2 := h125.mpr h91
  have z7 : D 43 3 := h126.mpr h92
  have z8 : D 11 1 := h130.mpr h94
  have z9 : D 13 2 := h131.mpr h95
  have z10 : D 19 0 := h146.mpr h99
  have z11 : D 50 5 := h147.mpr h100
  have z12 : D 22 2 := h155.mpr h103
  have z13 : D 51 4 := h159.mpr h106
  have z14 : D 47 0 := h179.mpr h109
  have z15 : D 41 5 := h181.mpr h110
  have z16 : D 55 1 := h184.mpr h105
  have z17 : D 37 4 := Classical.byContradiction (mt h191.mpr h84)
  have z18 : D 21 5 := Classical.byContradiction (mt h192.mpr h85)
  have z19 : D 3 5 := Classical.byContradiction (mt h193.mpr h93)
  have z20 : D 33 1 := Classical.byContradiction (mt h194.mpr h96)
  have z21 : D 1 3 := Classical.byContradiction (mt h195.mpr h97)
  have z22 : D 52 0 := Classical.byContradiction (mt h196.mpr h98)
  have z23 : D 44 1 := Classical.byContradiction (mt h197.mpr h101)
  have z24 : D 38 3 := Classical.byContradiction (mt h198.mpr h102)
  have z25 : D 2 4 := Classical.byContradiction (mt h199.mpr h104)
  have z26 : D 34 0 := Classical.byContradiction (mt h200.mpr h107)
  have z27 : D 0 2 := Classical.byContradiction (mt h201.mpr h108)
  have z28 : D 14 5 := Classical.byContradiction (mt h202.mpr h111)
  have z29 : ¬ D 5 2 := fun hq => h67 ⟨z1, hq, a, z27⟩
  have z30 : D 1 2 := Classical.byContradiction (mt h180.mpr z29)
  have z31 : ¬ D 13 3 := fun hq => h64 ⟨z9, hq, z30, z21⟩
  have z32 : D 5 3 := Classical.byContradiction (mt h178.mpr z31)
  have z33 : ¬ D 12 0 := fun hq => h78 ⟨z1, z32, hq, z4⟩
  have z34 : D 13 0 := h141.mpr z33
  have z35 : ¬ D 6 2 := fun hq => h41 ⟨z3, hq, b, z27⟩
  have z36 : ¬ D 2 1 := fun hq => h150.mp hq b
  have z37 : D 16 4 := h26.resolve_right z36
  have z38 : ¬ D 0 4 := h149.mp z37
  have z39 : D 20 2 := h44.resolve_left z38
  have z40 : D 2 2 := Classical.byContradiction (mt h165.mpr z35)
  have z41 : ¬ D 22 4 := fun hq => h31 ⟨z12, hq, z40, z25⟩
  have z42 : D 6 4 := Classical.byContradiction (mt h156.mpr z41)
  have z43 : ¬ D 16 2 := h169.mp z39
  have z44 : D 22 1 := h45.resolve_left z43
  have z46 : ¬ D 11 3 := fun hq => h20 ⟨z8, hq, c, z21⟩
  have z47 : D 3 3 := Classical.byContradiction (mt h140.mpr z46)
  have z48 : ¬ D 43 5 := fun hq => h18 ⟨z7, hq, z47, z19⟩
  have z49 : D 11 5 := Classical.byContradiction (mt h139.mpr z48)
  have z50 : ¬ D 41 1 := fun hq => h68 ⟨z8, z49, hq, z15⟩
  have z51 : D 43 1 := h135.mpr z50
  have z52 : ¬ D 33 3 := fun hq => h13 ⟨z20, hq, z51, z7⟩
  have z53 : D 41 3 := h189.mpr z52
  have z54 : ¬ D 19 4 := fun hq => h51 ⟨z10, hq, d, z25⟩
  have z55 : D 3 4 := Classical.byContradiction (mt h171.mpr z54)
  have z56 : ¬ D 51 5 := fun hq => h34 ⟨z13, hq, z55, z19⟩
  have z57 : D 19 5 := Classical.byContradiction (mt h160.mpr z56)
  have z58 : ¬ D 50 0 := fun hq => h24 ⟨z10, z57, hq, z11⟩
  have z59 : D 51 0 := h164.mpr z58
  have z60 : ¬ D 34 4 := fun hq => h39 ⟨z26, hq, z59, z13⟩
  have z61 : D 50 4 := h174.mpr z60
  by_cases z62 : D 5 1
  · have z63 : ¬ D 6 0 := fun hq => h40 ⟨z1, z62, hq, z3⟩
    have z64 : D 7 0 := h132.mpr z63
    have z65 : ¬ D 7 2 := fun hq => h65 ⟨d, z40, z64, hq⟩
    have z67 : D 3 2 := Classical.byContradiction (mt h145.mpr z65)
    have z68 : ¬ D 39 5 := fun hq => h9 ⟨z6, hq, z67, z19⟩
    have z69 : D 7 5 := Classical.byContradiction (mt h129.mpr z68)
    by_cases z70 : D 38 0
    · have z71 : ¬ D 38 5 := fun hq => h25 ⟨z64, z69, z70, hq⟩
      have z76 : D 6 5 := Classical.byContradiction (mt h148.mpr z71)
      have z77 : ¬ D 36 1 := fun hq => h47 ⟨z3, z76, hq, z2⟩
      have z78 : D 38 1 := h137.mpr z77
      have z79 : ¬ D 44 3 := fun hq => h29 ⟨z78, z24, z23, hq⟩
      have z81 : D 36 3 := Classical.byContradiction (mt h154.mpr z79)
      have z82 : ¬ D 12 5 := fun hq => h16 ⟨z4, hq, z81, z2⟩
      have z83 : D 44 5 := h190.mpr z82
      by_cases z84 : D 11 2
      · have z86 : ¬ D 13 1 := fun hq => h10 ⟨z8, z84, hq, z9⟩
        have z89 : D 15 1 := h115.mpr z86
        have z90 : ¬ D 15 3 := fun hq => h70 ⟨z62, z32, z89, hq⟩
        have z91 : D 23 4 := h22.resolve_right z90
        have z92 : ¬ D 23 2 := fun hq => h38 ⟨z67, z55, hq, z91⟩
        have z93 : D 27 3 := h59.resolve_right z92
        have z94 : ¬ D 27 4 := fun hq => h69 ⟨z47, z55, z93, hq⟩
        have z95 : D 15 2 := h35.resolve_left z94
        exact (show ¬ D 15 2 from fun hq => h162.mp hq z84) z95
      · have z96 : D 13 1 := h19.resolve_left z84
        have z97 : ¬ D 15 1 := fun hq => h115.mp hq z96
        have z98 : D 29 4 := h1.resolve_right z97
        have z100 : D 15 2 := h162.mpr z84
        have z101 : ¬ D 15 3 := fun hq => h36 ⟨z67, z47, z100, hq⟩
        have z102 : D 23 4 := h22.resolve_right z101
        have z107 : D 7 3 := Classical.byContradiction (mt h144.mpr z101)
        by_cases z113 : D 5 4
        · have z115 : ¬ D 23 1 := fun hq => h37 ⟨z62, z113, hq, z102⟩
          have z116 : D 29 3 := h32.resolve_right z115
          exact (show ¬ D 5 3 from fun hq => h46 ⟨hq, z113, z116, z98⟩) z32
        · have z117 : D 21 4 := h116.mpr z113
          have z118 : ¬ D 37 5 := fun hq => h2 ⟨z117, z18, z17, hq⟩
          have z119 : D 5 5 := Classical.byContradiction (mt h117.mpr z118)
          have z120 : ¬ D 36 0 := fun hq => h4 ⟨z1, z119, hq, z2⟩
          have z121 : D 37 0 := h136.mpr z120
          have z122 : ¬ D 37 1 := fun hq => h14 ⟨z121, hq, z70, z78⟩
          have z126 : D 39 1 := h175.mpr z122
          have z127 : ¬ D 33 2 := fun hq => h57 ⟨z20, hq, z126, z6⟩
          have z131 : D 37 2 := h188.mpr z127
          by_cases z132 : D 14 0
          · have z133 : ¬ D 14 3 := fun hq => h11 ⟨z64, z107, z132, hq⟩
            have z134 : ¬ D 14 1 := fun hq => h21 ⟨z34, z96, z132, hq⟩
            have z138 : D 6 3 := Classical.byContradiction (mt h133.mpr z133)
            have z139 : ¬ D 12 1 := fun hq => h5 ⟨z3, z138, hq, z4⟩
            exact z134 (h142.mpr z139)
          · have z140 : D 47 5 := h60.resolve_right z132
            by_cases z143 : D 13 5
            · have z144 : ¬ D 47 1 := fun hq => h52 ⟨z96, z143, hq, z140⟩
              have z145 : D 44 0 := h79.resolve_left z144
              exact (show ¬ D 13 0 from fun hq => h83 ⟨hq, z143, z145, z83⟩) z34
            · have z146 : D 41 2 := h33.resolve_left z143
              have z147 : ¬ D 37 3 := fun hq => h80 ⟨z131, hq, z146, z53⟩
              have z148 : D 45 3 := h186.mpr z147
              have z149 : ¬ D 45 5 := fun hq => h77 ⟨z32, z119, z148, hq⟩
              exact z149 (h187.mpr z143)
    · have z150 : D 47 3 := h49.resolve_right z70
      by_cases z155 : D 15 3
      · have z156 : ¬ D 15 2 := fun hq => h36 ⟨z67, z47, hq, z155⟩
        have z161 : ¬ D 15 1 := fun hq => h70 ⟨z62, z32, hq, z155⟩
        have z164 : D 13 1 := Classical.byContradiction (mt h115.mpr z161)
        have z165 : ¬ D 11 2 := fun hq => h10 ⟨z8, hq, z164, z9⟩
        exact z156 (h162.mpr z165)
      · have z166 : D 23 4 := h22.resolve_right z155
        have z167 : ¬ D 23 2 := fun hq => h38 ⟨z67, z55, hq, z166⟩
        have z168 : D 27 3 := h59.resolve_right z167
        have z169 : ¬ D 27 4 := fun hq => h69 ⟨z47, z55, z168, hq⟩
        have z170 : D 15 2 := h35.resolve_left z169
        have z172 : D 7 3 := Classical.byContradiction (mt h144.mpr z155)
        have z173 : ¬ D 47 5 := fun hq => h17 ⟨z172, z69, z150, hq⟩
        have z174 : D 14 0 := h60.resolve_left z173
        have z175 : ¬ D 14 3 := fun hq => h11 ⟨z64, z172, z174, hq⟩
        have z180 : D 6 3 := Classical.byContradiction (mt h133.mpr z175)
        have z181 : ¬ D 12 1 := fun hq => h5 ⟨z3, z180, hq, z4⟩
        have z184 : D 14 1 := h142.mpr z181
        have z185 : ¬ D 13 1 := fun hq => h21 ⟨z34, hq, z174, z184⟩
        have z186 : D 11 2 := h19.resolve_right z185
        exact (show ¬ D 15 2 from fun hq => h162.mp hq z186) z170
  · have z187 : D 6 0 := h56.resolve_left z62
    have z189 : D 7 1 := h134.mpr z62
    have z190 : ¬ D 7 2 := fun hq => h23 ⟨c, z30, z189, hq⟩
    have z191 : D 3 2 := Classical.byContradiction (mt h145.mpr z190)
    have z192 : ¬ D 39 5 := fun hq => h9 ⟨z6, hq, z191, z19⟩
    have z193 : D 7 5 := Classical.byContradiction (mt h129.mpr z192)
    by_cases z194 : D 23 4
    · have z195 : ¬ D 23 2 := fun hq => h38 ⟨z191, z55, hq, z194⟩
      have z196 : ¬ D 23 0 := fun hq => h58 ⟨z187, z42, hq, z194⟩
      have z210 : D 19 2 := Classical.byContradiction (mt h163.mpr z195)
      have z211 : ¬ D 22 0 := fun hq => h30 ⟨z10, z210, hq, z12⟩
      exact z196 (h176.mpr z211)
    · have z212 : D 15 3 := h22.resolve_left z194
      have z213 : ¬ D 15 2 := fun hq => h36 ⟨z191, z47, hq, z212⟩
      have z214 : D 27 4 := h35.resolve_right z213
      have z215 : ¬ D 27 3 := fun hq => h69 ⟨z47, z55, hq, z214⟩
      have z216 : D 23 2 := h59.resolve_left z215
      have z217 : D 7 4 := Classical.byContradiction (mt h143.mpr z194)
      have z220 : D 11 2 := Classical.byContradiction (mt h162.mpr z213)
      have z223 : ¬ D 19 2 := h163.mp z216
      have z224 : D 22 0 := h15.resolve_left z223
      have z225 : ¬ D 23 0 := fun hq => h176.mp hq z224
      have z226 : D 30 3 := h63.resolve_right z225
      by_cases z229 : D 21 1
      · have z230 : ¬ D 21 0 := fun hq => h3 ⟨hq, z229, z224, z44⟩
        have z231 : ¬ D 21 4 := fun hq => h12 ⟨z189, z217, z229, hq⟩
        have z232 : D 5 4 := Classical.byContradiction (mt h116.mpr z231)
        have z233 : ¬ D 20 0 := fun hq => h6 ⟨z1, z232, hq, z5⟩
        exact z230 (h118.mpr z233)
      · have z234 : D 55 5 := h71.resolve_right z229
        have z235 : ¬ D 55 4 := fun hq => h50 ⟨z217, z193, hq, z234⟩
        have z236 : D 37 1 := h55.resolve_left z235
        have z237 : ¬ D 37 5 := fun hq => h61 ⟨z189, z193, z236, hq⟩
        have z238 : D 5 5 := Classical.byContradiction (mt h117.mpr z237)
        have z239 : ¬ D 36 0 := fun hq => h4 ⟨z1, z238, hq, z2⟩
        have z240 : D 37 0 := h136.mpr z239
        have z241 : ¬ D 52 4 := fun hq => h76 ⟨z240, z17, z22, hq⟩
        have z244 : D 39 4 := Classical.byContradiction (mt h170.mpr z235)
        have z246 : D 36 4 := Classical.byContradiction (mt h185.mpr z241)
        have z247 : ¬ D 20 5 := fun hq => h73 ⟨z5, hq, z246, z2⟩
        have z248 : D 52 5 := h183.mpr z247
        by_cases z249 : D 22 5
        · have z250 : ¬ D 55 0 := fun hq => h43 ⟨z224, z249, hq, z234⟩
          have z251 : D 52 1 := h62.resolve_right z250
          exact (show ¬ D 22 1 from fun hq => h74 ⟨hq, z249, z251, z248⟩) z44
        · have z252 : D 50 2 := h54.resolve_left z249
          have z253 : D 54 5 := h182.mpr z249
          by_cases z254 : D 6 5
          · have z255 : ¬ D 36 1 := fun hq => h47 ⟨z3, z254, hq, z2⟩
            have z256 : ¬ D 54 4 := fun hq => h72 ⟨z42, z254, hq, z253⟩
            have z257 : D 38 1 := h137.mpr z255
            have z258 : ¬ D 38 0 := fun hq => h14 ⟨z240, z236, hq, z257⟩
            have z263 : D 39 0 := h151.mpr z258
            have z264 : ¬ D 34 2 := fun hq => h82 ⟨z26, hq, z263, z6⟩
            have z265 : D 38 4 := Classical.byContradiction (mt h152.mpr z256)
            have z266 : ¬ D 38 2 := fun hq => h53 ⟨hq, z265, z252, z61⟩
            exact z266 (h173.mpr z264)
          · have z267 : D 36 1 := h48.resolve_left z254
            have z269 : D 38 5 := h148.mpr z254
            have z270 : ¬ D 14 3 := fun hq => h81 ⟨z24, z269, hq, z28⟩
            have z271 : D 6 3 := Classical.byContradiction (mt h133.mpr z270)
            have z273 : ¬ D 30 4 := fun hq => h42 ⟨z271, z42, z226, hq⟩
            have z274 : D 15 0 := h8.resolve_left z273
            have z276 : ¬ D 14 0 := h128.mp z274
            have z277 : D 47 5 := h60.resolve_right z276
            have z278 : ¬ D 47 2 := fun hq => h0 ⟨z220, z49, hq, z277⟩
            have z279 : D 43 2 := Classical.byContradiction (mt h112.mpr z278)
            have z280 : ¬ D 39 3 := fun hq => h7 ⟨z6, hq, z279, z7⟩
            have z282 : D 47 3 := h138.mpr z280
            have z283 : ¬ D 38 0 := fun hq => h66 ⟨hq, z24, z14, z282⟩
            have z285 : D 39 0 := h151.mpr z283
            have z286 : ¬ D 34 2 := fun hq => h82 ⟨z26, hq, z285, z6⟩
            have z287 : D 38 2 := h173.mpr z286
            have z288 : ¬ D 38 4 := fun hq => h53 ⟨z287, hq, z252, z61⟩
            have z289 : D 54 4 := h152.mpr z288
            have z290 : ¬ D 54 0 := fun hq => h27 ⟨z285, z244, hq, z289⟩
            have z291 : ¬ D 54 1 := fun hq => h28 ⟨z267, z246, hq, z289⟩
            have z292 : D 52 1 := Classical.byContradiction (mt h153.mpr z291)
            have z293 : ¬ D 55 0 := fun hq => h75 ⟨z22, z292, hq, z16⟩
            exact z293 (h167.mpr z290)


variable {X : Type*} [Fintype X] {H : Set (Word X)} {T : Word X → Finset X}

lemma step_ne (G : GoodMap H T) (x : Word X) (i j : X) (ne : i ≠ j) :
    ¬ ((x ∈ H ∧ i ∉ T x) ∧ (x ∈ H ∧ j ∉ T x) ∧
      (StablePuncture.flip j (StablePuncture.flip i x) ∈ H ∧
       i ∉ T (StablePuncture.flip j (StablePuncture.flip i x))) ∧
      (StablePuncture.flip j (StablePuncture.flip i x) ∈ H ∧
       j ∉ T (StablePuncture.flip j (StablePuncture.flip i x)))) := by
  rintro ⟨a,b,c,d⟩
  have neq : x ≠ StablePuncture.flip j (StablePuncture.flip i x) := by
    intro e
    have h := congrFun e i
    rw [other ne,same] at h
    cases hx : x i <;> simp [hx] at h
  obtain ⟨k,hk,hh⟩ := G.nc _ a.1 _ c.1 neq
  by_cases hi : k = i
  · subst k; exact hk.elim a.2 c.2
  by_cases hj : k = j
  · subst k; exact hk.elim b.2 d.2
  rw [other hj,other hi] at hh
  exact hh rfl

lemma slice (G : GoodMap H T) (p : ℕ) (hn : Fintype.card X = 2*p+1)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (e : Fin 6 → X) (hinj : Function.Injective e) (W : ℕ → Word X)
    (wf : ∀ x i, W (step x i) = StablePuncture.flip (e i) (W x))
    (hh : ∀ c ∈ zone, W c ∉ H)
    (a : W 0 ∈ H) (b : e 0 ∉ T (W 0)) (c : e 1 ∉ T (W 0))
    (d : W 1 ∈ H ∧ e 1 ∉ T (W 1)) (f : W 2 ∈ H ∧ e 0 ∉ T (W 2)) : False := by
  let D (x : ℕ) (i : Fin 6) := W x ∈ H ∧ e i ∉ T (W x)
  refine obstruction D ?_ ?_ ?_ ?_ ⟨a,b⟩ ⟨a,c⟩ d f
  · intro x _ i
    dsimp [D]
    rw [wf]
    exact (G.uniqueEdge (StablePuncture.flip (e i) (W x)) (e i)).trans (by rw [twice])
  · intro x hx i h; exact hh x hx h.1
  · intro x hx i j hij
    dsimp [D]
    rw [wf,wf]
    have h (k : X) := G.edge (StablePuncture.flip k (W x)) k (by rw [twice]; exact hh x hx)
    exact (G.tournament p hn ht (hh x hx) _ _ (hinj.ne hij)).imp
      (fun u => ⟨(h _).1,u⟩) (fun u => ⟨(h _).1,u⟩)
  · intro x _ i j hij
    dsimp [D]
    rw [wf,wf]
    exact step_ne G _ _ _ (hinj.ne hij)

open scoped Classical

noncomputable def cube (e : Fin 6 → X) (w : Word X) (m : ℕ) : Word X :=
  fun k => if ∃ i, e i = k ∧ m.testBit i.val = true then !(w k) else w k

lemma base (e : Fin 6 → X) (w : Word X) : cube e w 0 = w := by
  funext k
  simp [cube]

lemma cube_step (e : Fin 6 → X) (he : Function.Injective e) (w : Word X)
    (m : ℕ) (i : Fin 6) :
    cube e w (step m i) = StablePuncture.flip (e i) (cube e w m) := by
  funext k
  by_cases h : k = e i
  · subst k
    rw [same]
    simp [cube,he.eq_iff,step,Nat.testBit_two_pow_self]
    <;> cases m.testBit i.val <;> simp
  rw [other h]
  have iff : (∃ j, e j = k ∧ (step m i).testBit j.val = true) ↔
      (∃ j, e j = k ∧ m.testBit j.val = true) := by
    refine exists_congr (fun j => and_congr_right (fun hj => ?_))
    have ne : i.val ≠ j.val := fun a => h (hj.symm.trans (congrArg e (Fin.ext a.symm)))
    simp [step,Nat.testBit_two_pow_of_ne ne]
  simp only [cube,iff]

variable {A : Type*} [AddCommGroup A]
lemma coords (two : ∀ z : A, z+z=0) (a b s : A)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b)
    (hs : s ≠ 0) (hsa : s+a ≠ 0) (hsb : s+b ≠ 0) (hsab : s+a+b ≠ 0) :
    Function.Injective (![a,b,s,s+a,s+b,s+a+b] : Fin 6 → A) := by
  have nz : a+b ≠ 0 := fun h => hab (add_right_cancel (h.trans (two b).symm))
  have sh : s+b+a ≠ 0 := by rwa [add_right_comm]
  have ap : a+s ≠ 0 := by rwa [add_comm]
  have bp : b+s ≠ 0 := by rwa [add_comm]
  have sa : s ≠ a := fun h => hsa (by rw [h,two])
  have sb : s ≠ b := fun h => hsb (by rw [h,two])
  have sa_b : s+a ≠ b := fun h => hsab (by rw [h,two])
  have sb_a : s+b ≠ a := fun h => sh (by rw [h,two])
  have sa_a : s+a ≠ a := fun h => hs (add_right_cancel (h.trans (zero_add _).symm))
  have sb_b : s+b ≠ b := fun h => hs (add_right_cancel (h.trans (zero_add _).symm))
  have sab_a : s+a+b ≠ a := by
    rw [add_right_comm]
    exact fun h => hsb (add_right_cancel (h.trans (zero_add _).symm))
  have sab_b : s+a+b ≠ b := fun h => hsa (add_right_cancel (h.trans (zero_add _).symm))
  have sab_s : s+a+b ≠ s := by rw [add_assoc]; exact fun h => nz (add_left_cancel (h.trans (add_zero _).symm))
  have sab_sa : s+a+b ≠ s+a := fun h => hb (add_left_cancel (h.trans (add_zero _).symm))
  have sab_sb : s+a+b ≠ s+b := by
    rw [add_right_comm]
    exact fun h => ha (add_left_cancel (h.trans (add_zero _).symm))
  have sa_s : s+a ≠ s := fun h => ha (add_left_cancel (h.trans (add_zero _).symm))
  have sb_s : s+b ≠ s := fun h => hb (add_left_cancel (h.trans (add_zero _).symm))
  have sa_sb : s+a ≠ s+b := fun h => hab (add_left_cancel h)
  intro i j he
  fin_cases i <;> fin_cases j <;> simp  at he ⊢ <;> grind only

end NCTwist
open NCTwist

theorem no_clash_teaching_syndrome_square_twist
    {X A : Type*} [Fintype X] [AddCommGroup A] (two : ∀ z : A, z+z=0)
    (p : ℕ) (hp : 1 ≤ p) (hn : Fintype.card X = 2*p+1)
    (H : Set (X → Bool))
    (hd : Fintype.card X * 2^Fintype.card X ≤ (Fintype.card X+1)*H.ncard)
    (T : (X → Bool) → Finset X)
    (ht : ∀ w ∈ H, (T w).card ≤ p)
    (hc : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ i, (i ∈ T g ∨ i ∈ T h) ∧ g i ≠ h i)
    (σ : (X → Bool) → A) (L : X → A)
    (hlab : Function.Injective L) (hnz : ∀ i, L i ≠ 0)
    (hall : ∀ z : A, z ≠ 0 → ∃ i, L i = z)
    (hσ : ∀ i w, σ (StablePuncture.flip i w) = σ w + L i)
    (hmem : ∀ w, w ∈ H ↔ σ w ≠ 0)
    (w : X → Bool) (hw : w ∈ H) (i j : X) (hij : i ≠ j)
    (hi : i ∉ T w) (hj : j ∉ T w) :
    (StablePuncture.flip i w ∈ H ∧ j ∉ T (StablePuncture.flip i w)) ↔
      ¬ (StablePuncture.flip j w ∈ H ∧ i ∉ T (StablePuncture.flip j w)) := by
  classical
  have e (x : Word X) (k : X) :
      (x ∈ H ∧ k ∉ T x) ↔ ¬ (StablePuncture.flip k x ∈ H ∧ k ∉ T (StablePuncture.flip k x)) := by
    apply no_clash_teaching_edge_saturation p hn H hd T ht hc
    · rw [same]; cases x k <;> decide
    exact fun _ h => (other h x).symm
  have G : GoodMap H T :=
    ⟨no_clash_teaching_critical_density_omitted_perfect_code p hp hn H hd T ht hc,hc,e,
     fun x k hx => (e x k).mpr (fun hh => hx hh.1)⟩
  constructor
  · intro wi wj
    let z := StablePuncture.flip j (StablePuncture.flip i w)
    have hz : z ∈ H := by
      by_contra bad
      have a := G.tournament p hn ht bad i j hij
      have l : StablePuncture.flip i z = StablePuncture.flip j w := by
        unfold z; rw [commute,twice]
      have r : StablePuncture.flip j z = StablePuncture.flip i w := by
        unfold z; rw [twice]
      rw [l,r] at a
      rcases a with q|q
      · exact (e w j).mp ⟨hw,hj⟩ ⟨wj.1,q⟩
      · exact (e w i).mp ⟨hw,hi⟩ ⟨wi.1,q⟩
    have sa : σ w + L i ≠ 0 := by rw [← hσ]; exact (hmem _).mp wi.1
    have sb : σ w + L j ≠ 0 := by rw [← hσ]; exact (hmem _).mp wj.1
    have sab : σ w + L i + L j ≠ 0 := by rw [← hσ,← hσ]; exact (hmem _).mp hz
    obtain ⟨a,ha⟩ := hall _ ((hmem _).mp hw)
    obtain ⟨b,hb⟩ := hall _ sa
    obtain ⟨c,hc'⟩ := hall _ sb
    obtain ⟨d,hd'⟩ := hall _ sab
    let f : Fin 6 → X := ![i,j,a,b,c,d]
    have inj : Function.Injective f := by
      have eq : L ∘ f = ![L i,L j,σ w,σ w+L i,σ w+L j,σ w+L i+L j] := by
        funext u; fin_cases u <;> simp [f,ha,hb,hc',hd']
      apply Function.Injective.of_comp (f := L) (g := f)
      rw [eq]
      exact coords two _ _ _ (hnz _) (hnz _) (hlab.ne hij) ((hmem _).mp hw) sa sb sab
    have F := cube_step f inj w
    have zero := base f w
    have one : cube f w 1 = StablePuncture.flip i w := by
      change cube f w (step 0 0) = _
      rw [F,zero] <;> rfl
    have two' : cube f w 2 = StablePuncture.flip j w := by
      change cube f w (step 0 1) = _
      rw [F,zero] <;> rfl
    refine slice G p hn ht f inj (cube f w) F ?_ (by rw [zero]; exact hw)
      (by rw [zero]; exact hi) (by rw [zero]; exact hj) (by rw [one]; exact wi) (by rw [two']; exact wj)
    intro m hm h
    apply (hmem _).mp h
    have u (m k) : σ (cube f w (step m k)) = σ (cube f w m) + L (f k) := by rw [F,hσ]
    simp only [zone,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change σ (cube f w (step 0 2)) = 0
      rw [u,zero]; change σ w + L a = 0; rw [ha,two]
    · change σ (cube f w (step 1 3)) = 0
      rw [u,one,hσ]; change σ w + L i + L b = 0; rw [hb,two]
    · change σ (cube f w (step 2 4)) = 0
      rw [u,two',hσ]; change σ w + L j + L c = 0; rw [hc',two]
    · change σ (cube f w (step (step 1 1) 5)) = 0
      rw [u,u,one,hσ]; change σ w + L i + L j + L d = 0; rw [hd',two]
    · change σ (cube f w (step (step (step (step 1 1) 2) 3) 4)) = 0
      rw [u,u,u,u,one,hσ]
      change σ w + L i + L j + L a + L b + L c = 0
      rw [ha,hb,hc']
      calc
        _ = (σ w + L i + (σ w + L i)) + (σ w + L j + (σ w + L j)) := by abel
        _ = 0 := by rw [two,two,zero_add]
    · change σ (cube f w (step (step (step 2 2) 3) 5)) = 0
      rw [u,u,u,two',hσ]
      change σ w + L j + L a + L b + L d = 0
      rw [ha,hb,hd']
      calc
        _ = (σ w + σ w) + ((σ w + L i + L j) + (σ w + L i + L j)) := by abel
        _ = 0 := by rw [two,two,zero_add]
    · change σ (cube f w (step (step (step 1 2) 4) 5)) = 0
      rw [u,u,u,one,hσ]
      change σ w + L i + L a + L c + L d = 0
      rw [ha,hc',hd']
      calc
        _ = (σ w + σ w) + ((σ w + L i + L j) + (σ w + L i + L j)) := by abel
        _ = 0 := by rw [two,two,zero_add]
  · intro wj
    by_contra wi
    have a := (e _ _).not.mp wi
    have b := (e _ _).not.mp wj
    rw [not_not] at a b
    rw [commute] at b
    exact step_ne G w i j hij ⟨⟨hw,hi⟩,⟨hw,hj⟩,b,a⟩
