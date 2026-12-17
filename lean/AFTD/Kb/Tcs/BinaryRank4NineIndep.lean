import AFTD.Prelude
import AFTD.Kb.Tcs.BinaryRank4NineVector

/-!
# binary_rank4_nine_indep

Topic: combinatorics   Node: d50fdd707735

Provenance: formalization of a published result. Source: scout/2612-26857-coherent-colorings-of-matroids.md:1340

A subset S of Fin 9 is independent in the binary matroid represented by binary_rank4_nine_vector if and only if the family of vectors (fun i : S => binary_rank4_nine_vector i.1) is linearly independent over ZMod 2.
-/

/-- Independence in the binary matroid represented by binary_rank4_nine_vector. -/
def binary_rank4_nine_indep (S : Set (Fin 9)) : Prop := LinearIndependent (ZMod 2) (fun (i : S) => binary_rank4_nine_vector i.1)
