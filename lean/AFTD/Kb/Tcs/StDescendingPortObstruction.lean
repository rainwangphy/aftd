import AFTD.Prelude
import AFTD.Kb.Tcs.StPairedCutObstruction

/-!
# st_descending_port_obstruction

Topic: graphs   Node: ea9ed41acc7f

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. Experiment 103932.

Three rows have contact sets forming the edges of a triangle on 0,1,2. Their six listed cuts give no connected traversal, whether taking the whole triangle or a nonempty proper consecutive part of it closed by a descending cut between its ends.
-/

-- Second test, experiment 103932. The donor order is 0, 1, 2.
namespace STFanTriangle

def word : List STPairCuts.Cut := [(3,0),(5,0),(5,2),(4,1),(3,1),(4,2)]

def contacts (i : Fin 3) : List ℕ :=
  (word.filter fun e => e.1 == 3 + i.val).map Prod.snd

-- Start at s and use k+1 consecutive edges of the cyclic donor order.
-- A proper arc is closed by one cut from its larger end to its smaller end.
def testWord (s k : Fin 3) : List STPairCuts.Cut :=
  let len := k.val + 1
  let rows := (List.range len).map fun t => 3 + ((s.val + t) % 3)
  let w := word.filter fun e => rows.contains e.1
  let t := (s.val + len) % 3
  if len == 3 then w else (max s.val t, min s.val t) :: w

def ports (w : List STPairCuts.Cut) : List ℕ := w.flatMap fun e => [e.1,e.2]

end STFanTriangle

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem st_descending_port_obstruction :
    STFanTriangle.word.length = 6 ∧
    (∀ i : Fin 3, let j := (i.val + 1) % 3;
      STFanTriangle.contacts i = [min i.val j, max i.val j]) ∧
    ∀ s k : Fin 3, let w := STFanTriangle.testWord s k;
      let xs := STFanTriangle.ports w;
      w.length = 2 * (k.val + 1) + (if k.val = 2 then 0 else 1) ∧
      xs.all (fun i => xs.count i == 2) = true ∧
      STPairCuts.trace xs w.length 0 = false := by
  decide +kernel
