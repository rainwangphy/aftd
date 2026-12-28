import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteRectangleRowTest

/-!
# bipartite_rectangles_no_popular_cut

Topic: graphs   Node: c3e69fcbf44e

Provenance: original. Related work: OP-3897, arXiv:2612.27174 §4 uses a partition for switches but allows pairs on the same side. Tests a stronger crossing requirement proposed in this campaign. No change to the source theorem.

There is a 12 by 16 Boolean matrix with exactly half the entries true in each row and in each column. Two columns are equal or complementary exactly when their indices are equal or both indices are less than two, with indexing from zero. The cells can be partitioned into alternating two by two rectangles so that the two rows of each rectangle have different values under one fixed Boolean labeling of the rows. But for every partition into alternating rectangles and for each of the first two columns, at least one rectangle has both its rows equal in value in that column. A partition is specified by row and column partner involutions at each cell. Each partner move flips the bit and preserves the other partner index.
-/

namespace CutTwelve
def v : Fin 12 → Fin 16 → Bool :=
  ![![true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false],
  ![true,true,false,true,true,false,true,false,true,true,false,false,true,false,false,false],
  ![true,true,true,true,false,false,false,true,true,true,false,false,true,false,false,false],
  ![true,true,false,false,false,false,false,false,true,false,true,true,false,true,true,true],
  ![true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true],
  ![true,true,false,false,false,false,false,false,false,true,true,true,false,true,true,true],
  ![false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,false],
  ![false,false,true,false,true,true,true,true,false,false,true,false,true,false,true,false],
  ![false,false,false,true,true,true,true,true,false,false,false,true,true,false,true,false],
  ![false,false,true,true,true,true,true,true,false,false,false,false,false,true,false,true],
  ![false,false,true,true,true,true,true,true,false,false,false,false,false,false,true,true],
  ![false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true]]
def r : Fin 12 → Fin 16 → Fin 12 :=
  ![![11,8,8,8,3,5,8,8,8,8,4,3,4,5,8,11],
  ![7,10,2,7,2,7,2,2,9,6,7,6,10,9,10,10],
  ![8,11,1,3,1,8,1,1,5,3,3,11,3,3,3,5],
  ![6,6,7,2,0,6,6,6,7,2,2,0,2,2,2,6],
  ![9,9,10,6,7,9,9,9,6,9,0,10,0,7,7,7],
  ![10,7,6,10,10,0,7,7,2,7,10,7,7,0,6,2],
  ![3,3,5,4,8,3,3,3,4,1,8,1,8,8,5,3],
  ![1,5,3,1,4,1,5,5,3,5,1,5,5,4,4,4],
  ![2,0,0,0,6,2,0,0,0,0,6,9,6,6,0,9],
  ![4,4,11,11,11,4,4,4,1,4,11,8,11,1,11,8],
  ![5,1,4,5,5,11,11,11,11,11,5,4,1,11,1,1],
  ![0,2,9,9,9,10,10,10,10,10,9,2,9,10,9,0]]
def c : Fin 12 → Fin 16 → Fin 16 :=
  ![![15,14,3,2,11,13,9,8,7,6,12,4,10,5,1,0],
  ![5,14,4,10,2,0,7,6,13,11,3,9,15,8,1,12],
  ![5,11,4,13,2,0,7,6,15,10,9,1,14,3,12,8],
  ![7,6,8,13,11,15,1,0,2,10,9,4,14,3,12,5],
  ![7,6,11,8,13,9,1,0,3,5,12,2,10,4,15,14],
  ![4,7,14,10,0,13,9,1,15,6,3,12,11,5,2,8],
  ![7,6,14,8,13,15,1,0,3,11,12,9,10,4,2,5],
  ![5,7,8,10,13,0,9,1,2,6,3,12,11,4,15,14],
  ![5,14,3,2,13,0,9,8,7,6,12,15,10,4,1,11],
  ![7,6,10,12,14,9,1,0,13,5,2,15,3,8,4,11],
  ![4,14,11,10,0,8,13,9,5,7,3,2,15,6,1,12],
  ![15,11,10,12,14,8,13,9,5,7,2,1,3,6,4,0]]
def side : Fin 12 → Bool := ![true,false,true,false,false,false,true,true,false,true,true,false]

def U : Finset (Fin 16) := {2,3,4,5,6,7}
def V : Finset (Fin 16) := {10,11,13,14,15}
end CutTwelve

open CutTwelve in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3200 in
theorem bipartite_rectangles_no_popular_cut :
    ∃ A : Fin 12 → Fin 16 → Bool,
    (∀ i, 2 * (Finset.univ.filter (fun j => A i j = true)).card = 16) ∧
    (∀ j, 2 * (Finset.univ.filter (fun i => A i j = true)).card = 12) ∧
    (∀ j k, ((∀ i, A i j = A i k) ∨ (∀ i, A i j ≠ A i k)) ↔
      j = k ∨ (j.val < 2 ∧ k.val < 2)) ∧
    (∃ (s : Fin 12 → Bool) (r : Fin 12 → Fin 16 → Fin 12) (c : Fin 12 → Fin 16 → Fin 16),
      (∀ i j, r (r i j) j = i ∧ c i (c i j) = j ∧
      r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
      A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j) ∧ ∀ i j, s (r i j) ≠ s i) ∧
    (∀ (r : Fin 12 → Fin 16 → Fin 12) (c : Fin 12 → Fin 16 → Fin 16),
      (∀ i j, r (r i j) j = i ∧ c i (c i j) = j ∧
      r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
      A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j) → ∀ b : Fin 16, b.val < 2 → ¬ ∀ i j, A (r i j) b ≠ A i b) := by
  refine ⟨CutTwelve.v, ?_, ?_, ?_, ⟨CutTwelve.side,CutTwelve.r,CutTwelve.c,?_,?_⟩, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro R C tile b hb split
  have big : CutTwelve.V.card < CutTwelve.U.card := by decide +kernel
  have forced : ∀ t : Fin 16, t.val < 2 → ∀ j ∈ CutTwelve.U, ∀ i, CutTwelve.v i t ≠ CutTwelve.v 11 t →
      CutTwelve.v i j ≠ CutTwelve.v 11 j → i.val < 3 := by decide +kernel
  have supply : ∀ i : Fin 12, i.val < 3 → ∀ k, CutTwelve.v i k ≠ CutTwelve.v 11 k → CutTwelve.v 11 k ≠ false →
      k ∈ CutTwelve.V := by decide +kernel
  have bit : ∀ j ∈ CutTwelve.U, CutTwelve.v 11 j = false := by decide +kernel
  apply big.not_ge
  apply bipartite_rectangle_row_test CutTwelve.v R C tile b split 11
  intro j hj i hi diff k hk change
  rw [bit j hj] at change
  exact supply i (forced b hb j hj i hi diff) k hk change
