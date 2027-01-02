import AFTD.Prelude
import AFTD.Kb.Tcs.StMatrixObstruction

/-!
# st_overload_obstruction

Topic: graphs   Node: d5e1b87f17fc

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. See also the endpoint technique in state/techniques/2026-12-29-op-4398-5.md. Experiments 103351,103362.

The list STMatrix.overload consists of distinct pairs with first coordinate below six and second coordinate below five. Every first coordinate has degree three. For every choice of six indices in Fin 4 the list selected by STMatrix.clip fails STMatrix.wins.
-/

namespace STMatrix

-- Reverse the order and exchange sides, so the six labels of degree
-- three are on the left again.
def overload : List Edge :=
  [(4,1),(4,3),(0,3),(2,3),(4,2),(3,2),(1,2),(2,4),(5,4),
   (5,2),(5,1),(1,3),(3,3),(1,0),(3,1),(2,0),(0,1),(0,0)]

def clip (a b c d e f : Fin 4) : List Edge :=
  let choices := [a.val,b.val,c.val,d.val,e.val,f.val]
  overload.filter fun t =>
    let j := choices[t.1]?.getD 3
    let indices := (overload.filter fun x => x.1 == t.1).map Prod.snd
    decide (j < 3) && indices[j]? != some t.2

end STMatrix

set_option maxHeartbeats 9000000
set_option maxRecDepth 4096

theorem st_overload_obstruction :
    STMatrix.overload.Nodup ∧
    (∀ t ∈ STMatrix.overload, t.1 < 6 ∧ t.2 < 5) ∧
    (∀ i : Fin 6, (STMatrix.overload.filter fun t => t.1 == i.val).length = 3) ∧
    ∀ a b c d e f : Fin 4,
      STMatrix.wins (STMatrix.clip a b c d e f) = false := by
  decide +kernel
