import AFTD.Prelude
import AFTD.Kb.Tcs.StPairedCutObstruction

/-!
# st_disjoint_pair_obstruction

Topic: graphs   Node: bef020ff1b59

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md.

In the listed ten blocks, each of five middle labels has two occurrences with disjoint donor sets between them. Donors range over five values. Every nonempty choice of two cuts per used middle fails the multiplicity or traversal test. Equal flanks at one occurrence are permitted.
-/

namespace STDisjCuts

open STPairCuts (Block Cut trace)

def blocks : List Block :=
  [(0,0,0),(0,1,0),(0,2,0),(0,3,1),(1,0,2),(1,4,2),(2,1,3),(3,3,4),(3,2,4),(4,4,0)]

def inputs (w : List Block) : Prop :=
  w.length = 10 ∧ (∀ z ∈ w, z.1 < 5 ∧ z.2.1 < 5 ∧ z.2.2 < 5) ∧
    ∀ t : Fin 5, let l := w.filter fun z => z.2.1 == t.val
                 l.length = 2 ∧
                   (l.map Prod.fst).Nodup ∧ (l.map fun z => z.2.2).Nodup ∧
                   ∀ z ∈ l, ∀ y ∈ l, z ≠ y → z.1 ≠ y.2.2

-- For a middle choose zero for no cuts. Otherwise 1,2,3,4 encode
-- left-left, left-right, right-left, right-right respectively.
def select (code : List ℕ) (seen : List ℕ) : List Block → List Cut
  | [] => []
  | (a,i,b) :: xs =>
    let j := (code[i]?).getD 0
    let rest := select code (i :: seen) xs
    if j == 0 then rest else
    let side := if seen.contains i then (j-1)%2 else (j-1)/2
    (if side == 0 then (a,5+i) else (5+i,b)) :: rest

def success (w : List Block) (a b c d e : Fin 5) : Bool :=
  let cuts := select [a.val,b.val,c.val,d.val,e.val] [] w
  let xs := cuts.flatMap fun e => [e.1,e.2]
  !cuts.isEmpty && xs.all (fun i => (xs.filter fun t => t == i).length == 2) &&
    trace xs cuts.length 0

end STDisjCuts

set_option maxHeartbeats 18000000
set_option maxRecDepth 4096

theorem st_disjoint_pair_obstruction :
    STDisjCuts.inputs STDisjCuts.blocks ∧
    (∀ a b c d e : Fin 5, STDisjCuts.success STDisjCuts.blocks a b c d e = false) := by
  unfold STDisjCuts.inputs
  decide +kernel
