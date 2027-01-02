import AFTD.Prelude
import AFTD.Kb.Tcs.StPairedCutObstruction

/-!
# st_permuted_boundary

Topic: graphs   Node: 56621ffee890

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Experiment 104614.

In the explicit six blocks of STBoundary.data each of two middle rows occurs three times with distinct left donors and distinct right donors from the same triple, among four donor labels in all. For every choice to skip each row or to select cuts of either side at two of its occurrences, there is no nonempty list of cuts with all used labels occurring twice and a connected traversal following the matched labels.
-/

open STPairCuts

namespace STBoundary

def data : List Block :=
  [(0,0,2),(1,0,0),(2,0,1),(1,1,3),(0,1,1),(3,1,0)]

def choices (w : List Block) : List (List Cut) :=
  match w with
  | [(a,i,b),(c,_,d),(e,_,f)] =>
    let s := 4+i
    [[],[(a,s),(c,s)],[(a,s),(s,d)],[(s,b),(c,s)],[(s,b),(s,d)],
     [(a,s),(e,s)],[(a,s),(s,f)],[(s,b),(e,s)],[(s,b),(s,f)],
     [(c,s),(e,s)],[(c,s),(s,f)],[(s,d),(e,s)],[(s,d),(s,f)]]
  | _ => []

def wins (u v : List Cut) : Bool :=
  let w := u ++ v
  let xs := w.flatMap fun e => [e.1,e.2]
  !w.isEmpty && xs.all (fun i => (xs.filter fun t => t == i).length == 2) &&
    STPairCuts.trace xs w.length 0

end STBoundary

open STBoundary
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem st_permuted_boundary :
    (∀ i : Fin 2, let R := STBoundary.data.filter fun z => z.2.1 == i.val
      R.length = 3 ∧ (R.map Prod.fst).Nodup ∧ (R.map fun z => z.2.2).Nodup ∧
        (∀ z ∈ R, z.1 < 4 ∧ z.2.2 ∈ R.map Prod.fst)) ∧
    (∀ u ∈ choices (STBoundary.data.take 3), ∀ v ∈ choices (STBoundary.data.drop 3),
       STBoundary.wins u v = false) := by
  decide +kernel
