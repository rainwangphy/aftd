import AFTD.Prelude

/-!
# partitionMatrix

Topic: combinatorics   Node: dc029b02f4e7

Provenance: formalization of a published result. Source: arXiv:2612.21051, Section 4

Given an equivalence relation π on Fin 4 (a Setoid (Fin 4)), partitionMatrix π is the 4 by 4 complex matrix whose (i, j)-th entry is (1 : ℂ) if π.r i j holds and 0 otherwise.
-/

/-- Complex 4x4 matrix B_π associated to an equivalence relation π on Fin 4, with (i,j) entry 1 if π.r i j and 0 otherwise. -/
noncomputable def partitionMatrix (π : Setoid (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ := open scoped Classical in fun i j => if π.r i j then 1 else 0
