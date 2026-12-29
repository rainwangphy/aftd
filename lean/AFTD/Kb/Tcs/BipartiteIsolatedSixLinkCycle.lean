import AFTD.Prelude
import AFTD.Kb.Tcs.BipartitePinnedSquareRequiresSix

/-!
# bipartite_isolated_six_link_cycle

Topic: graphs   Node: b5a3d3c43303

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. Strategy obstruction in experiments 91870, 91873 and 91877 testing the need for initial square discrepancy in the six-link method.

Take the three explicit arrays before, after and solved in HexLink, each listing directed pairs for six columns of eight rows. Valid means that each column has four pairs using each of rows 0 through 7 once, and each row occurs as a first coordinate three times. Cancellation deletes pairs of opposite directed edges from the list of all entries. In this 8 by 6 example one flips an alternating rectangle between columns 0,3 and rows 2,5. The conclusion asserts all the following together. All three arrays are valid. The lists of first coordinates for solved and after are identical column by column, in the same order. The canceled lists for before and solved are both empty. The canceled list for after is exactly [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] in this order. For any of the six columns of after and any two distinct indices among its four pairs, exchanging just the two second coordinates in that column gives an array whose canceled list has length at least eight.
-/

namespace HexLink
abbrev M := List (List (ℕ × ℕ))

def after : M :=
  [[(0,1),(3,7),(5,2),(6,4)],[(0,3),(1,2),(4,6),(5,7)],
   [(0,6),(1,4),(2,3),(7,5)],[(1,7),(2,5),(3,4),(6,0)],
   [(2,6),(3,0),(4,5),(7,1)],[(4,1),(5,0),(6,2),(7,3)]]

def before : M :=
  (after.set 0 [(0,5),(3,7),(2,1),(6,4)]).set 3 [(1,7),(5,4),(3,2),(6,0)]

def solved : M :=
  [[(0,4),(3,2),(5,7),(6,1)],[(0,3),(1,6),(4,7),(5,2)],
   [(0,6),(1,5),(2,3),(7,4)],[(1,4),(2,5),(3,7),(6,0)],
   [(2,6),(3,0),(4,1),(7,5)],[(4,0),(5,1),(6,2),(7,3)]]

def valid (L : M) : Bool :=
  L.length == 6 && L.all (fun f => f.length == 4 &&
    (List.range 8).all fun i => (f.map Prod.fst ++ f.map Prod.snd).count i == 1) &&
    (List.range 8).all (fun i => (L.flatten.map Prod.fst).count i == 3)

def change (p : Fin 6) (i j : Fin 4) : M :=
  let f := after[p.val]?.getD []
  let a := f[i.val]?.getD (0,0)
  let b := f[j.val]?.getD (0,0)
  after.set p.val ((f.set i.val (a.1,b.2)).set j.val (b.1,a.2))

end HexLink

open HexLink in
theorem bipartite_isolated_six_link_cycle :
    valid before = true ∧ valid after = true ∧ valid solved = true ∧
    solved.map (List.map Prod.fst) = after.map (List.map Prod.fst) ∧
    PinnedSquare.cancel before.flatten = [] ∧
    PinnedSquare.cancel solved.flatten = [] ∧
    PinnedSquare.cancel after.flatten = [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] ∧
    ∀ p : Fin 6, ∀ i j : Fin 4, i ≠ j →
      8 ≤ (PinnedSquare.cancel (change p i j).flatten).length := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  decide +kernel
