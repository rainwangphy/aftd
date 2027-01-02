import AFTD.Prelude
import AFTD.Kb.Tcs.StPairedCutObstruction

/-!
# st_one_reverse_obstruction

Topic: graphs   Node: 6e4267c0870c

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Experiments 104115 and 104123.

There is an ordered family STOneReverse.blocks of 18 blocks with six middle labels and six donors. Each middle has three blocks with pairwise distinct left donors and pairwise distinct right donors. Every nonempty proper subset of the middles has strictly more left neighbors than its size. The test STOneReverse.test returns false for each z from 0 through 18. It tries all choices of zero or two slots per middle, assigning a right cut to slot z if used and left cuts to the rest, and tests for a nonempty exchange with multiplicity two and connected traversal. But using slots 0,1,12,13 with right cuts at 1 and 12 passes STOneReverse.wins. Indices start at zero.
-/

namespace STOneReverse
abbrev Block := ℕ × ℕ × ℕ
abbrev Cut := ℕ × ℕ

def blocks : List Block :=
  [(0,0,1),(0,3,1),(0,2,1),(0,1,5),(1,1,4),(5,5,5),
   (2,5,4),(4,5,0),(4,3,2),(2,1,1),(2,0,5),(1,2,5),
   (1,3,0),(1,0,3),(5,4,5),(0,4,3),(3,4,1),(3,2,0)]

def inputs : Prop :=
  blocks.length = 18 ∧ (∀ z ∈ blocks, z.1 < 6 ∧ z.2.1 < 6 ∧ z.2.2 < 6) ∧
  ∀ t : Fin 6, let l := blocks.filter fun z => z.2.1 == t.val
               l.length = 3 ∧ (l.map Prod.fst).Nodup ∧ (l.map fun z => z.2.2).Nodup

def expands (s : ℕ) : Bool :=
  let A := (List.range 6).filter (fun j => s.testBit j)
  let D := (blocks.filter (fun z => A.contains z.2.1)).map Prod.fst
  A.length < D.eraseDups.length

def place (rights : List ℕ) (x : Block × ℕ) : Cut :=
  let (d,t,e) := x.1
  if rights.contains x.2 then (6+t,e) else (d,6+t)

def oddDonors : List Cut → ℕ
  | [] => 0
  | (a,b) :: xs => (1 <<< min a b) ^^^ oddDonors xs

-- For each row, either use no slots or delete exactly one slot.
def choices (z i : ℕ) : List (ℕ × List ℕ) :=
  let slots := blocks.zipIdx.filter fun b => b.1.2.1 == i
  (0,[]) :: slots.map fun skip =>
    let ys := slots.filter fun b => b.2 != skip.2
    (oddDonors (ys.map (place [z])), ys.map Prod.snd)

def wins (rights used : List ℕ) : Bool :=
  let cuts := (blocks.zipIdx.filter fun z => used.contains z.2).map (place rights)
  let xs := cuts.flatMap fun t => [t.1,t.2]
  !cuts.isEmpty && xs.all (fun i => (xs.filter fun t => t == i).length == 2) &&
      STPairCuts.trace xs cuts.length 0

-- Prune odd donor multiplicities which cannot be changed later.
def available (q : List (List (ℕ × List ℕ))) : ℕ :=
  q.foldr (fun os b => os.foldr (fun o c => o.1 ||| c) b) 0

def finds (z par : ℕ) (w : List ℕ) : List (List (ℕ × List ℕ)) → Bool
  | [] => par == 0 && wins [z] w
  | os :: qs =>
    let m := available qs
    os.any fun o =>
      let p := par ^^^ o.1
      (p &&& m) == p && finds z p (w ++ o.2) qs

-- z is the only location assigned a right cut. For z = 18 use only left cuts.
def test (z : ℕ) : Bool := finds z 0 [] ([4,5,2,3,0,1].map (choices z))

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private theorem site0 : test 0 = false := by decide +kernel
private theorem site1 : test 1 = false := by decide +kernel
private theorem site2 : test 2 = false := by decide +kernel
private theorem site3 : test 3 = false := by decide +kernel
private theorem site4 : test 4 = false := by decide +kernel
private theorem site5 : test 5 = false := by decide +kernel
private theorem site6 : test 6 = false := by decide +kernel
private theorem site7 : test 7 = false := by decide +kernel
private theorem site8 : test 8 = false := by decide +kernel
private theorem site9 : test 9 = false := by decide +kernel
private theorem site10 : test 10 = false := by decide +kernel
private theorem site11 : test 11 = false := by decide +kernel
private theorem site12 : test 12 = false := by decide +kernel
private theorem site13 : test 13 = false := by decide +kernel
private theorem site14 : test 14 = false := by decide +kernel
private theorem site15 : test 15 = false := by decide +kernel
private theorem site16 : test 16 = false := by decide +kernel
private theorem site17 : test 17 = false := by decide +kernel
private theorem site18 : test 18 = false := by decide +kernel

end STOneReverse

open STOneReverse

theorem st_one_reverse_obstruction :
    inputs ∧ ((List.range 62).all fun j => expands (j+1)) = true ∧
    (∀ i : Fin 19, test i.val = false) ∧ wins [1,12] [0,1,12,13] = true := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold inputs
    decide +kernel
  · decide +kernel
  · intro i
    fin_cases i
    · exact site0
    · exact site1
    · exact site2
    · exact site3
    · exact site4
    · exact site5
    · exact site6
    · exact site7
    · exact site8
    · exact site9
    · exact site10
    · exact site11
    · exact site12
    · exact site13
    · exact site14
    · exact site15
    · exact site16
    · exact site17
    · exact site18
  · decide +kernel
