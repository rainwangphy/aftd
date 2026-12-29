import AFTD.Prelude

/-!
# balanced_reserved_proposal_obstruction

Topic: fair_division   Node: 4ccc4303e7d3

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Experiments 91461, 91465 and 91467. See reserved.md. This rules out maintaining all original proposal prices. It does not disprove the main statement.

Take two observers, indexed by false and true, and items 0 to 7. Assign false the quartet scores 3 on 3567, 2 on 0245 and 4567 and 1 on 0123 and 0347. Give true 3 on 0567, 2 on 2345 and 1 on 1357 and 3467. All other scores are zero. A triple is worth the highest score of a containing quartet. Reserve any two items. Each ordinary triple has proposal score the best, over adjoining a reserved item, of the minimum triple value inside the resulting quartet. Let either observer propose a maximizing ordinary triple e and the other a maximizing ordinary triple f distinct from e, excluding e when maximizing. For any assignment of the reserved items and disjoint pairs P in e and Q in f, if the first observer reaches its proposal score with P and its own reserved item, the second falls strictly short with Q and the other reserved item. Item j is encoded as 2^j, and the mask of a set of distinct items is their sum. The two distinct ordered reserve choices a and b designate which proposer receives which reserve.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 2048
namespace Tags3369

def items : List ℕ := [1,2,4,8,16,32,64,128]

abbrev Trio := ℕ × ℕ × ℕ

def pairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: l => l.map (fun y => (x,y)) ++ pairs l

def triples : List ℕ → List Trio
  | [] => []
  | x :: l => (pairs l).map (fun p => (x,p)) ++ triples l

def retained (e : Trio) : List ℕ :=
  [e.1 + e.2.1, e.1 + e.2.2, e.2.1 + e.2.2]

def v (i : Bool) (p : ℕ) : ℕ :=
  if i then
    if p &&& 225 = p then 3 else
    if p &&& 60 = p then 2 else
    if p &&& 170 = p ∨ p &&& 216 = p then 1 else 0
  else
    if p &&& 232 = p then 3 else
    if p &&& 53 = p ∨ p &&& 240 = p then 2 else
    if p &&& 15 = p ∨ p &&& 153 = p then 1 else 0

def floorScore (i : Bool) (a : ℕ) (e : Trio) : ℕ :=
  let x := e.1
  let y := e.2.1
  let z := e.2.2
  min (min (v i (x+y+z)) (v i (x+y+a))) (min (v i (x+z+a)) (v i (y+z+a)))

def bid (i : Bool) (a b : ℕ) (e : Trio) : ℕ :=
  max (floorScore i a e) (floorScore i b e)

def leaders (i : Bool) (a b : ℕ) (l : List Trio) :=
  let best := (l.map (bid i a b)).foldr max 0
  l.filter (fun e => bid i a b e == best)

def ordinary (a b : ℕ) := triples ((items.erase a).erase b)

def denied (a b : ℕ) (i : Bool) :=
  ∀ e ∈ leaders i a b (ordinary a b),
  ∀ f ∈ leaders (!i) a b ((ordinary a b).erase e),
  ∀ p ∈ retained e, bid i a b e ≤ v i (p+a) →
  ∀ q ∈ retained f, p &&& q = 0 → v (!i) (q+b) < bid (!i) a b f

instance deniedDec (a b : ℕ) (i : Bool) : Decidable (denied a b i) := by
  unfold denied
  infer_instance

end Tags3369
open Tags3369

theorem balanced_reserved_proposal_obstruction :
    ∀ a ∈ items, ∀ b ∈ items, a ≠ b → ∀ i : Bool, denied a b i := by
  decide +kernel
