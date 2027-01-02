import AFTD.Prelude
import AFTD.Kb.Tcs.StPairedCutObstruction

/-!
# st_extra_contact_obstructions

Topic: graphs   Node: d8979f82a43c

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Experiments 104519 and 104675.

Two auxiliary rules fail on explicit words. In broad, two rows each offer all six donor labels between their two injective sides but no connected exchange exists. In forced, the three rows on four donors are injective on each side and every nonempty subfamily sees more donors than rows. With the initial extra cuts (0,9),(1,9) required, no exchange works. The thirteen codes per row are either a skip or one omitted slot and two side bits.
-/

open STPairCuts

namespace STExtra

def broad : List Block :=
  [(0,0,1),(1,1,2),(3,0,4),(4,1,5),(5,0,2),(3,1,0)]

def forced : List Block :=
  [(1,0,2),(2,1,3),(3,2,3),(2,0,0),(0,0,3),(0,1,0),(3,1,2),(0,2,0),(2,2,2)]

def valid (w : List Block) (m n : ℕ) : Prop :=
  (∀ z ∈ w, z.1 < n ∧ z.2.1 < m ∧ z.2.2 < n) ∧
  ∀ t : Fin m, let l := w.filter fun z => z.2.1 == t.val
               l.length = 3 ∧ (l.map Prod.fst).Nodup ∧ (l.map fun z => z.2.2).Nodup

def occurs (w : List Block) (i d : ℕ) : Bool :=
  w.any fun z => z.2.1 == i && (z.1 == d || z.2.2 == d)

def strict (s : ℕ) : Bool :=
  let A := (List.range 3).filter fun j => s.testBit j
  let W := (List.range 4).filter fun d => A.any (fun i => occurs forced i d)
  A.length < W.length

-- The nonzero codes omit one of the three slots. Two bits specify
-- the sides at the other two, in order. Middle labels start at six.
def selected (code seen : List ℕ) : List Block → List Cut
  | [] => []
  | (a,i,b) :: xs =>
    let v := (code[i]?).getD 0
    let skip := (v-1)/4
    let j := (seen.filter fun e => e == i).length
    let rest := selected code (i :: seen) xs
    if v == 0 || j == skip then rest else
    let right := (v-1).testBit (if j < skip then j else j-1)
    (if right then (6+i,b) else (a,6+i)) :: rest

def works (L : List Cut) : Bool :=
  let xs := L.flatMap fun e => [e.1,e.2]
  !L.isEmpty && xs.all (fun i => (xs.filter fun t => t == i).length == 2) &&
    STPairCuts.trace xs L.length 0

-- The two compulsory cuts use a fresh middle label nine.
def fixed (a b c : Fin 13) : Bool :=
  works ([(0,9),(1,9)] ++ selected [a.val,b.val,c.val] [] forced)

end STExtra

open STExtra

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem st_extra_contact_obstructions :
    STExtra.valid broad 2 6 ∧
    (∀ t : Fin 2, ∀ d : Fin 6, occurs broad t.val d.val = true) ∧
    (∀ a b : Fin 13, works (selected [a.val,b.val] [] broad) = false) ∧
    STExtra.valid forced 3 4 ∧
    (∀ s : Fin 8, s.val ≠ 0 → STExtra.strict s.val = true) ∧
    (∀ a b c : Fin 13, STExtra.fixed a b c = false) := by
  unfold STExtra.valid
  decide +kernel
