import AFTD.Prelude
import AFTD.Kb.Tcs.StPairedCutObstruction

/-!
# st_single_triple_obstruction

Topic: graphs   Node: a33aadf852a9

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. Experiment 103841.

In the indicated eleven blocks on five donors and five middles, the first middle has three occurrences and each other one has two. Donor labels on each side are injective per middle and each donor occurs in at least two different rows. No choice of two incident cuts per used middle satisfies the nonempty traversal test.
-/

namespace STSingleTriple

open STPairCuts (Block Cut)

def blocks : List Block :=
  [(0,1,0),(0,0,1),(1,2,2),(2,1,1),(1,0,3),(3,0,4),
   (4,3,1),(3,2,1),(4,4,1),(1,4,0),(1,3,0)]

def inputs (w : List Block) : Prop :=
  w.length = 11 ∧ (∀ z ∈ w, z.1 < 5 ∧ z.2.1 < 5 ∧ z.2.2 < 5) ∧
    (∀ t : Fin 5,
      let l := w.filter fun z => z.2.1 == t.val
      l.length = (if t.val = 0 then 3 else 2) ∧
        (l.map Prod.fst).Nodup ∧ (l.map fun z => z.2.2).Nodup) ∧
    (∀ d : Fin 5,
      let l := w.filter fun z => (z.1 == d.val) || (z.2.2 == d.val)
      2 ≤ (l.map fun z => z.2.1).eraseDups.length)

-- Entries denote skip, left, right by 0, 1, 2. Codes 1 to 4 use the
-- first two occurrences, 5 to 8 the first and third, 9 to 12 the last two.
def sides : ℕ → List ℕ
  | 1 => [1,1,0]
  | 2 => [1,2,0]
  | 3 => [2,1,0]
  | 4 => [2,2,0]
  | 5 => [1,0,1]
  | 6 => [1,0,2]
  | 7 => [2,0,1]
  | 8 => [2,0,2]
  | 9 => [0,1,1]
  | 10 => [0,1,2]
  | 11 => [0,2,1]
  | 12 => [0,2,2]
  | _ => [0,0,0]

-- Donors are 0 through 4 and middle ports are 5 through 9.
def select (code seen : List ℕ) : List Block → List Cut
  | [] => []
  | (a,i,b) :: xs =>
    let side := ((sides ((code[i]?).getD 0))[seen.count i]?).getD 0
    let rest := select code (i :: seen) xs
    if side == 0 then rest else
    (if side == 1 then (a,5+i) else (5+i,b)) :: rest

-- The smaller endpoint is the donor. Each use toggles its bit.
def oddDonors : List Cut → ℕ
  | [] => 0
  | (a,b) :: xs => (1 <<< min a b) ^^^ oddDonors xs

def success (w : List Block) (a : Fin 13) (b c d e : Fin 5) : Bool :=
  let cuts := select [a.val,b.val,c.val,d.val,e.val] [] w
  let xs := cuts.flatMap fun t => [t.1,t.2]
  oddDonors cuts == 0 && !cuts.isEmpty &&
    xs.all (fun i => (xs.filter fun t => t == i).length == 2) &&
    STPairCuts.trace xs cuts.length 0

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

-- Split the kernel reduction into batches of 625 choices.
private theorem batch0 : ∀ b c d e : Fin 5, success blocks 0 b c d e = false := by decide +kernel
private theorem batch1 : ∀ b c d e : Fin 5, success blocks 1 b c d e = false := by decide +kernel
private theorem batch2 : ∀ b c d e : Fin 5, success blocks 2 b c d e = false := by decide +kernel
private theorem batch3 : ∀ b c d e : Fin 5, success blocks 3 b c d e = false := by decide +kernel
private theorem batch4 : ∀ b c d e : Fin 5, success blocks 4 b c d e = false := by decide +kernel
private theorem batch5 : ∀ b c d e : Fin 5, success blocks 5 b c d e = false := by decide +kernel
private theorem batch6 : ∀ b c d e : Fin 5, success blocks 6 b c d e = false := by decide +kernel
private theorem batch7 : ∀ b c d e : Fin 5, success blocks 7 b c d e = false := by decide +kernel
private theorem batch8 : ∀ b c d e : Fin 5, success blocks 8 b c d e = false := by decide +kernel
private theorem batch9 : ∀ b c d e : Fin 5, success blocks 9 b c d e = false := by decide +kernel
private theorem batch10 : ∀ b c d e : Fin 5, success blocks 10 b c d e = false := by decide +kernel
private theorem batch11 : ∀ b c d e : Fin 5, success blocks 11 b c d e = false := by decide +kernel
private theorem batch12 : ∀ b c d e : Fin 5, success blocks 12 b c d e = false := by decide +kernel

end STSingleTriple

open STSingleTriple

theorem st_single_triple_obstruction :
    STSingleTriple.inputs STSingleTriple.blocks ∧
    (∀ (a : Fin 13) (b c d e : Fin 5),
      STSingleTriple.success STSingleTriple.blocks a b c d e = false) := by
  constructor
  · unfold STSingleTriple.inputs
    decide +kernel
  intro a
  fin_cases a
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4
  · exact batch5
  · exact batch6
  · exact batch7
  · exact batch8
  · exact batch9
  · exact batch10
  · exact batch11
  · exact batch12
