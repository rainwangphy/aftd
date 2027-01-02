import AFTD.Prelude
import AFTD.Kb.Tcs.StPairedCutObstruction

/-!
# st_inner_cut_obstruction

Topic: graphs   Node: 81a13561958d

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Experiment 103676.

STInnerCuts.blocks has three occurrences per middle i. Its left list is 3+2i,i,j and right list is i,j,4+2i with j the cyclic successor modulo three. These lists are separately injective. None of the choices of skipping each middle or cutting twice using just its inner flanks R1,L2,R2,L3 gives success in the paired traversal.
-/

namespace STInnerCuts

open STPairCuts (Block Cut)

def blocks : List Block :=
  [(3,0,0),(0,0,1),(5,1,1),(1,0,4),(1,1,2),(7,2,2),(2,1,6),(2,2,0),(0,2,8)]

-- Each middle has its own first left and last right donor.
-- All other donors are in {0,1,2}.
def inputs (w : List Block) : Prop :=
  w.length = 9 ∧ (∀ z ∈ w, z.1 < 9 ∧ z.2.1 < 3 ∧ z.2.2 < 9) ∧
    ∀ t : Fin 3,
      let i := t.val
      let j := (i+1)%3
      let l := w.filter fun z => z.2.1 == i
      let left := l.map Prod.fst
      let right := l.map fun z => z.2.2
      l.length = 3 ∧ left.Nodup ∧ right.Nodup ∧ j < 3 ∧
        left = [3+2*i,i,j] ∧ right = [i,j,4+2*i]

-- Zero means skip, one means cut on the left, two on the right.
-- The five possible pairs are R1 L2, R1 R2, R1 L3, L2 L3 and R2 L3.
def sides : ℕ → List ℕ
  | 1 => [2,1,0]
  | 2 => [2,2,0]
  | 3 => [2,0,1]
  | 4 => [0,1,1]
  | 5 => [0,2,1]
  | _ => [0,0,0]

-- Middle labels at the ports start at 9, beyond all donor labels.
def select (code seen : List ℕ) : List Block → List Cut
  | [] => []
  | (a,i,b) :: xs =>
    let j := (code[i]?).getD 0
    let side := ((sides j)[seen.count i]?).getD 0
    let rest := select code (i :: seen) xs
    if side == 0 then rest else
    (if side == 1 then (a,9+i) else (9+i,b)) :: rest

def success (w : List Block) (a b c : Fin 6) : Bool :=
  let cuts := select [a.val,b.val,c.val] [] w
  let xs := cuts.flatMap fun e => [e.1,e.2]
  !cuts.isEmpty && xs.all (fun i => (xs.filter fun t => t == i).length == 2) &&
    STPairCuts.trace xs cuts.length 0

end STInnerCuts

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem st_inner_cut_obstruction :
    STInnerCuts.inputs STInnerCuts.blocks ∧
    (∀ a b c : Fin 6, STInnerCuts.success STInnerCuts.blocks a b c = false) := by
  unfold STInnerCuts.inputs
  decide +kernel
