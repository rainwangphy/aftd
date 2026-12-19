import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticFiveTurnPfaffianExample

/-!
# tree_partition_cut_coset_example

Topic: graphs   Node: e3e281221c44

Provenance: helper lemma. OP-3798, IN-2355. Check the singleton shortcut from In2339/Plan.md on graph6 FEnbg. The generators are the three nonterminal stars and the star at 0 toggled at the edge from 1 to 5. Count all surviving translates by binary table lookup.

Take the seven vertex stars with little-endian edge masks 7, 56, 448, 1545, 578, 2196 and 3360. Among masks on twelve edges with six bits set, retain those for which both colors are connected by propagation from the first vertex. For each retained mask count how many translates by the binary span of 1545, 2196, 3360 and 23 are retained, including itself. There are 172 masks. Every multiplicity is two or four. Exactly 156 masks have multiplicity two and 16 have multiplicity four.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 4100
namespace Q3798Harvest

def sevenStars : List Nat := [7,56,448,1545,578,2196,3360]
def sevenPairs := treePairs sevenStars 6

def translates : List Nat :=
  [1545,2196,3360,7 ^^^ 16].foldl (fun xs v => xs ++ xs.map (· ^^^ v)) [0]

def multiplicities (xs : List Nat) :=
  let bits := xs.foldl (fun m x => m ||| (1 <<< x)) (0:Nat)
  xs.map fun x => (translates.filter fun y => ((bits >>> (x ^^^ y)) &&& 1) == 1).length

end Q3798Harvest

open Q3798Harvest in
theorem tree_partition_cut_coset_example :
    sevenPairs.length = 172 ∧
    let sizes := multiplicities sevenPairs
    sizes.all (fun n => n == 2 || n == 4) = true ∧
    (sizes.filter (· == 2)).length = 156 ∧ (sizes.filter (· == 4)).length = 16 := by
  decide +kernel
