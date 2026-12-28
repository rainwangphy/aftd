import AFTD.Prelude

/-!
# bipartite_rectangle_frozen_matching

Topic: graphs   Node: 4f709e6f496b

Provenance: original. Related work: OP-3897, arXiv:2612.27174 section 6. Tests a proposed approach by local changes to perfect matchings of true diagonals. The paper does not require this approach.

There exists a four by six Boolean matrix with three true entries per row and two per column. Two lists of six ordered pairs of cells are given, written (L k,R k) and (U k,V k). In both lists every pair is the true diagonal of an alternating rectangle, the endpoints cover exactly the true cells and distinct pairs have disjoint endpoints. The first list misses at least one false cell among the other corners. For every two distinct pairs in that list, neither of the two alternative pairings of their four endpoints gives two valid true diagonals. The second list covers all false cells by its other corners.
-/

namespace DiagonalTrap

def bits : Fin 4 → Fin 6 → Bool :=
  ![![true,true,false,true,false,false],
    ![true,false,true,false,true,false],
    ![false,true,true,false,false,true],
    ![false,false,false,true,true,true]]

def first : Fin 6 → Fin 4 × Fin 6 :=
  ![(0,0),(0,1),(0,3),(1,0),(1,4),(2,1)]
def second : Fin 6 → Fin 4 × Fin 6 :=
  ![(2,2),(3,4),(1,2),(3,5),(2,5),(3,3)]
def left : Fin 6 → Fin 4 × Fin 6 :=
  ![(1,0),(0,0),(0,1),(2,1),(2,2),(1,2)]
def right : Fin 6 → Fin 4 × Fin 6 :=
  ![(3,3),(2,5),(1,4),(3,4),(0,3),(3,5)]

end DiagonalTrap

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem bipartite_rectangle_frozen_matching :
    ∃ (A : Fin 4 → Fin 6 → Bool) (L R U V : Fin 6 → Fin 4 × Fin 6),
    let edge := fun a b : Fin 4 × Fin 6 =>
      A a.1 a.2 = true ∧ A b.1 b.2 = true ∧
      A a.1 b.2 = false ∧ A b.1 a.2 = false
    let covers := fun P Q : Fin 6 → Fin 4 × Fin 6 =>
      (∀ k, edge (P k) (Q k)) ∧
      (∀ i j, A i j = true ↔ ∃ k, P k = (i,j) ∨ Q k = (i,j)) ∧
      (∀ k l, k ≠ l → P k ≠ P l ∧ P k ≠ Q l ∧ Q k ≠ Q l)
    let full := fun P Q : Fin 6 → Fin 4 × Fin 6 =>
      ∀ i j, A i j = false → ∃ k,
        ((P k).1 = i ∧ (Q k).2 = j) ∨ ((Q k).1 = i ∧ (P k).2 = j)
    (∀ i, 2 * (Finset.univ.filter (fun j => A i j = true)).card = 6) ∧
    (∀ j, 2 * (Finset.univ.filter (fun i => A i j = true)).card = 4) ∧
    covers L R ∧ ¬full L R ∧
    (∀ k l, k ≠ l →
      ¬ (edge (L k) (L l) ∧ edge (R k) (R l)) ∧
      ¬ (edge (L k) (R l) ∧ edge (R k) (L l))) ∧
    covers U V ∧ full U V := by
  refine ⟨DiagonalTrap.bits, DiagonalTrap.first, DiagonalTrap.second,
    DiagonalTrap.left, DiagonalTrap.right, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel
