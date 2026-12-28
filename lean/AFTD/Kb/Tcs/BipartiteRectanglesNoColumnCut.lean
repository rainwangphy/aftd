import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteRectangleRowTest

/-!
# bipartite_rectangles_no_column_cut

Topic: graphs   Node: 0ebfc06f0f79

Provenance: original. Related work: OP-3897, arXiv:2612.27174 §4 uses a partition for switches but allows pairs on the same side. Tests a stronger crossing requirement proposed in this campaign. No change to the source theorem.

There is a symmetric 14 by 14 Boolean matrix with exactly half the entries true in each row and in each column. The cells can be partitioned into alternating two by two rectangles so that the two rows of each rectangle have different values under one fixed Boolean labeling of the rows. But for every partition into alternating rectangles and for every column, at least one rectangle has both its rows equal in value in that column. A partition is specified by row and column partner involutions at each cell. Each partner move flips the bit and preserves the other partner index.
-/

namespace CutFourteen
def v : Fin 14 → Fin 14 → Bool :=
  ![![true,true,true,false,false,true,true,true,true,false,false,false,false,false],
  ![true,true,true,true,true,false,false,true,true,false,false,false,false,false],
  ![true,true,true,true,true,true,true,false,false,false,false,false,false,false],
  ![false,true,true,false,false,false,false,false,false,true,true,true,true,true],
  ![false,true,true,false,false,false,false,false,false,true,true,true,true,true],
  ![true,false,true,false,false,false,false,false,false,true,true,true,true,true],
  ![true,false,true,false,false,false,false,false,false,true,true,true,true,true],
  ![true,true,false,false,false,false,false,false,false,true,true,true,true,true],
  ![true,true,false,false,false,false,false,false,false,true,true,true,true,true],
  ![false,false,false,true,true,true,true,true,true,true,false,false,false,false],
  ![false,false,false,true,true,true,true,true,true,false,true,false,false,false],
  ![false,false,false,true,true,true,true,true,true,false,false,true,false,false],
  ![false,false,false,true,true,true,true,true,true,false,false,false,true,false],
  ![false,false,false,true,true,true,true,true,true,false,false,false,false,true]]
def r : Fin 14 → Fin 14 → Fin 14 :=
  ![![10,11,12,12,11,6,8,8,6,8,10,6,8,6],
  ![13,10,11,7,6,10,13,6,7,6,7,11,6,7],
  ![12,12,10,8,8,7,6,10,12,7,6,8,12,8],
  ![7,13,7,10,10,13,11,13,10,10,11,13,10,10],
  ![6,6,13,13,13,11,10,12,13,11,13,10,13,12],
  ![11,8,8,11,12,12,12,11,11,12,12,12,11,11],
  ![4,4,9,9,1,0,2,1,0,1,2,0,1,0],
  ![3,9,3,1,9,2,9,9,1,2,1,9,9,1],
  ![9,5,5,2,2,9,0,0,9,0,9,2,0,2],
  ![8,7,6,6,7,8,7,7,8,13,8,7,7,13],
  ![0,1,2,3,3,1,4,2,3,3,0,4,3,3],
  ![5,0,1,5,0,4,3,5,5,4,3,1,5,5],
  ![2,2,0,0,5,5,5,4,2,5,5,5,2,4],
  ![1,3,4,4,4,3,1,3,4,9,4,3,4,9]]
def c : Fin 14 → Fin 14 → Fin 14 :=
  ![![10,4,3,2,1,13,9,12,11,6,0,8,7,5],
  ![6,5,11,10,12,1,0,9,13,7,3,2,4,8],
  ![12,8,7,11,13,9,10,2,1,5,6,3,0,4],
  ![2,7,0,13,12,11,10,1,9,8,6,5,4,3],
  ![1,0,4,10,2,9,11,13,12,5,3,6,8,7],
  ![3,2,1,0,10,11,9,12,13,6,4,5,7,8],
  ![1,0,3,2,12,13,10,9,11,7,6,8,4,5],
  ![2,6,0,10,12,9,1,11,13,5,3,7,4,8],
  ![8,2,1,11,13,10,9,12,0,6,5,3,7,4],
  ![8,6,3,2,12,10,1,11,0,13,5,7,4,9],
  ![10,5,7,13,12,1,11,2,9,8,0,6,4,3],
  ![3,4,11,0,1,9,10,12,13,5,6,2,7,8],
  ![12,8,3,2,10,11,9,13,1,6,4,5,0,7],
  ![6,7,4,10,2,11,0,1,12,13,3,5,8,9]]
def side : Fin 14 → Bool := ![true,true,true,true,true,true,false,false,false,true,false,false,false,false]

def row (b : Fin 14) : Fin 14 :=
  ![3,5,7,0,0,1,1,2,2,9,10,11,12,13] b
def U (b : Fin 14) : Finset (Fin 14) :=
  if 3 ≤ b.val ∧ b.val < 9 then {9,10,11,12,13} else {3,4,5,6,7,8}
def V (b : Fin 14) : Finset (Fin 14) :=
  if b.val < 3 then {9,10,11,12,13} else {0,1,2}
def P (b i : Fin 14) : Prop :=
  if 3 ≤ b.val ∧ b.val < 9 then 9 ≤ i.val else i.val < 3
instance (b i : Fin 14) : Decidable (P b i) := by unfold P; split <;> infer_instance

set_option maxHeartbeats 1800000 in
lemma forced : ∀ b, ∀ j ∈ U b, ∀ i, v i b ≠ v (row b) b → v i j ≠ v (row b) j →
    P b i := by decide +kernel

set_option maxHeartbeats 1800000 in
lemma supply : ∀ b i, P b i → ∀ k, v i k ≠ v (row b) k →
    v (row b) k ≠ decide (9 ≤ b.val) → k ∈ V b := by decide +kernel

end CutFourteen

open CutFourteen in
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3200 in
theorem bipartite_rectangles_no_column_cut :
    ∃ A : Fin 14 → Fin 14 → Bool,
    (∀ i, 2 * (Finset.univ.filter (fun j => A i j = true)).card = 14) ∧
    (∀ j, 2 * (Finset.univ.filter (fun i => A i j = true)).card = 14) ∧
    (∀ i j, A i j = A j i) ∧
    (∃ (s : Fin 14 → Bool) (r : Fin 14 → Fin 14 → Fin 14) (c : Fin 14 → Fin 14 → Fin 14),
      (∀ i j, r (r i j) j = i ∧ c i (c i j) = j ∧
      r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
      A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j) ∧ ∀ i j, s (r i j) ≠ s i) ∧
    (∀ (r : Fin 14 → Fin 14 → Fin 14) (c : Fin 14 → Fin 14 → Fin 14),
      (∀ i j, r (r i j) j = i ∧ c i (c i j) = j ∧
      r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
      A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j) → ∀ b : Fin 14, ¬ ∀ i j, A (r i j) b ≠ A i b) := by
  refine ⟨CutFourteen.v, ?_, ?_, ?_, ⟨CutFourteen.side,CutFourteen.r,CutFourteen.c,?_,?_⟩, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro R C tile b split
  have big : ∀ t, (CutFourteen.V t).card < (CutFourteen.U t).card := by decide +kernel
  have bit : ∀ t, ∀ j ∈ CutFourteen.U t, CutFourteen.v (CutFourteen.row t) j = decide (9 ≤ t.val) := by decide +kernel
  apply (big b).not_ge
  apply bipartite_rectangle_row_test CutFourteen.v R C tile b split (CutFourteen.row b)
  intro j hj i hi diff k hk change
  rw [bit b j hj] at change
  exact CutFourteen.supply b i (CutFourteen.forced b j hj i hi diff) k hk change
