import AFTD.Prelude
import AFTD.Kb.Tcs.StPairedCutObstruction

/-!
# st_cycle_slot_obstruction

Topic: graphs   Node: ec9fcabad9cd

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. Experiment 103728.

In the displayed eight slots for a four-cycle each label edge occurs once in either orientation. Selecting exactly one orientation per edge always gives each label twice but never traverses all four cut links from the first left port to the last right one.
-/

-- First test, experiment 103728. The Boolean is true for a reversed edge.
namespace STCycleSlots

def slots : List (ℕ × Bool) :=
  [(0,false),(1,false),(0,true),(3,true),(2,false),(3,false),(2,true),(1,true)]

def oriented (z : ℕ × Bool) : STPairCuts.Cut :=
  let j := (z.1 + 1) % 4
  if z.2 then (j,z.1) else (z.1,j)

def choose (a b c d : Bool) : List STPairCuts.Cut :=
  let code := [a,b,c,d]
  (slots.filter fun z => z.2 == (code[z.1]?).getD false).map oriented

def ports (w : List STPairCuts.Cut) : List ℕ := w.flatMap fun e => [e.1,e.2]

end STCycleSlots

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem st_cycle_slot_obstruction :
    STCycleSlots.slots.length = 8 ∧
    (∀ i : Fin 4, ∀ b : Bool, STCycleSlots.slots.count (i.val,b) = 1) ∧
    ∀ a b c d : Bool, let w := STCycleSlots.choose a b c d;
      w.length = 4 ∧ (∀ i : Fin 4, (STCycleSlots.ports w).count i.val = 2) ∧
      STPairCuts.trace (STCycleSlots.ports w) w.length 0 = false := by
  decide +kernel
