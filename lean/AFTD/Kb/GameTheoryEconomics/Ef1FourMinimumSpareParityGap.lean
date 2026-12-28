import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotStarObstruction

/-!
# ef1_four_minimum_spare_parity_gap

Topic: fair_division   Node: 185a4760e333

Provenance: helper lemma. IN-3257 for OP-4560, Open Question 1 in Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves existence for three agents. Step toward ef1_four_vacancy_second_round and ef1_arbitrary_valuations_four_agents. Counterexample to the proposed local six-marker criterion with a minimum-arrival spare. Experiments 87516, 87518 and 87523.

On four fixed private bases and two groups of three mobile markers there exist three strict orders on the 64 base and count states such that no EF1 seating covers all three occupied slots. The spare shadow takes all placements, all possible spares, and all their shortenings by at most one mobile marker. Every base can be spared without an arrival. On axes 01,02,03 for each group, exactly three flags have two rainbow blocks. The lower color is the repeated or missing favorite. At each needed upper board some spare receives zero new markers using pending-only comparison deletions. Among those spares choose the one of smallest current rank for the first observer. This disproves the local parity implication for three covered occupied slots. The bases stay fixed throughout.
-/

namespace EfBurden3257
open EfStarEx
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

/-- A rank for each of the 4 × 4 × 4 states. -/
def rank (u x : ℕ) : ℕ := (u >>> (6*x)) % 64

def strictRank (u : ℕ) : Prop :=
  ∃ v : ℕ, (List.range 64).all (fun x => rank v (rank u x) == x) = true

def start : Board := (0,16,32,48)

def ax : List Axis := [(4,1),(4,2),(4,3),(1,1),(1,2),(1,3)]

def ends : List Axis → List (List Axis)
  | [] => [[]]
  | i::t =>
    let ss := ends t
    ss.map ((i.1,0) :: ·) ++ ss.map (i :: ·)

def parts (x : ℕ) : List Board :=
  (List.range (x+1)).flatMap fun i =>
    (List.range (x-i+1)).flatMap fun j =>
      (List.range (x-i-j+1)).map fun k => (i,j,k,x-i-j-k)

def plus (r p : Board) (u : ℕ) : Board :=
  let (a,b,c,d) := r
  let (i,j,k,l) := p
  (a+i*u,b+j*u,c+k*u,d+l*u)

def entries (r : Board) : List ℕ := [r.1,r.2.1,r.2.2.1,r.2.2.2]

/-- Fill only the missing markers of either kind. -/
def complete (r : Board) : List Board :=
  let x := ((entries r).map fun a => a / 4 % 4).sum
  let y := ((entries r).map fun a => a % 4).sum
  (parts (3-x)).flatMap fun p =>
    (parts (3-y)).map fun q => plus (plus r p 4) q 1

def atSlot (r : Board) (i : ℕ) : ℕ :=
  if i = 0 then r.1 else if i = 1 then r.2.1 else if i = 2 then r.2.2.1 else r.2.2.2

/-- Retain the bundle or delete one marker arriving since state a. -/
def shortList (a x : ℕ) : List ℕ :=
  x :: ((if a / 4 < x / 4 then [x-4] else []) ++
    (if a % 4 < x % 4 then [x-1] else []))

def accepts (v : ℕ) (r p : Board) (x : ℕ) : Bool :=
  let vx := rank v x
  let o := shortList (atSlot r (x/16)) x
  let bestOwn := (o.map (rank v)).foldl max 0
  (entries p).all fun y =>
    decide (rank v y ≤ bestOwn) ||
    (shortList (atSlot r (y/16)) y).any fun z => decide (rank v z ≤ vx)

/-- Match the observers to the three slots other than j. -/
def canSpare (u v w : ℕ) (r p : Board) (j : ℕ) : Bool :=
  let go (a b c : ℕ) :=
    (accepts u r p a && ((accepts v r p b && accepts w r p c) ||
      (accepts v r p c && accepts w r p b))) ||
    (accepts u r p b && ((accepts v r p a && accepts w r p c) ||
      (accepts v r p c && accepts w r p a))) ||
    (accepts u r p c && ((accepts v r p a && accepts w r p b) ||
      (accepts v r p b && accepts w r p a)))
  let (a,b,c,d) := p
  if j = 0 then go b c d else if j = 1 then go a c d else
    if j = 2 then go a b d else go a b c

def slots : List ℕ := [0,1,2,3]
def offers (u v w : ℕ) (p : Board) :=
  slots.filter (canSpare u v w start p)

def maskOf (x : ℕ) := (shortList (x/16*16) x).foldl (fun s y => s ||| (1 <<< y)) 0

def lows (u v w : ℕ) : ℕ :=
  (complete start).foldl (fun s p =>
    (offers u v w p).foldl (fun t j => t ||| maskOf (atSlot p j)) s) 0

def fails (u v w s : ℕ) : Bool :=
  (complete start).all fun p =>
    (offers u v w p).isEmpty || (entries p).any fun x => (maskOf x &&& s) == 0

def favSlot (u : ℕ) (p : Board) : ℕ :=
  ((entries p).foldl (fun a b => if rank u a < rank u b then b else a) p.1) / 16

def lower (u v w : ℕ) (p : Board) : ℕ :=
  let x := favSlot u p
  let y := favSlot v p
  let z := favSlot w p
  if x = y ∨ x = z then x else if y = z then y else 6-(x+y+z)

/-- On every needed face the minimum number of arrivals is zero.
Return 4 when no such spare exists. -/
def upper (u v w : ℕ) (r : Board) : ℕ :=
  let can (i : ℕ) := (complete r).any fun p =>
    atSlot p i == atSlot r i && canSpare u v w r p i
  slots.foldl (fun i j =>
    if i == 4 || decide (rank u (atSlot r j) < rank u (atSlot r i)) then
      if can j then j else i
    else i) 4

/-- Four is an error penalty for a face without a zero-arrival spare. -/
def highOrder (f : Board → ℕ) (i j k : Axis) : ℕ :=
  let a := put start i
  let b := put a j
  let c := put b k
  if (f start == 4 || f a == 4 || f b == 4 || f c == 4) then 4
  else order f start i j k

def top (f : Board → ℕ) : List Axis → ℕ
  | [i,j,k] => highOrder f i j k + highOrder f i k j + highOrder f j i k +
    highOrder f j k i + highOrder f k i j + highOrder f k j i
  | _ => 0

def tally (u v w : ℕ) : ℕ :=
  ((trios ax).map fun (es,ls) =>
    if es.length = 3 then
      ((ends es).map fun p =>
        let r := p.foldl put start
        let m := ((ends ls).map (count (lower u v w) r)).sum
        if m = 0 then 0 else m * top (upper u v w) p).sum
    else 0).sum

def U : ℕ := 0xa7b6506239444f1cdf72c3801af562d703389e61722aee77b76060f9b2da87fea4d0df57a0725e091aab48f51d0c85bc
def V : ℕ := 0xa2db05cb8d1fe71c154aa1db982ffca7bdeb77eeafcf6f658185992903cd6945c31219c6bb52004d18c124b78c92239c
def W : ℕ := 0x4f6f7a66fdfc17eedd1e4265ff9c3446bcaac78a2ed6c9ad2823970622cda5c6cc1168d054685a6125009c320fce07de
def S : ℕ := 0x1000337ff1377

end EfBurden3257

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

open EfBurden3257 in
theorem ef1_four_minimum_spare_parity_gap :
    ∃ u v w s : ℕ, strictRank u ∧ strictRank v ∧ strictRank w ∧
      lows u v w = s ∧ fails u v w s = true ∧
      (slots.all fun j => (complete start).any fun p =>
        atSlot p j == 16*j && canSpare u v w start p j) = true ∧
      EfBurden3257.tally u v w = 3 := by
  refine ⟨U,V,W,S,⟨0x59b440f9586881ead3d64daaba27f2209fcf9e6e54eac5dcd0c133698f7b401b45dc72bc1b14a96633423af9780cb770,?_⟩,⟨0xb6686caa5dfaa623b98fbdb590ffbda32aff46f80324249fe059c0c1771e55dd162f329a64160419b1cdc50f1352e20c,?_⟩,⟨0xbf6f78d7cba6e7e8ec0e99edea4822aa85e51e1c3245a342040d1654cecb7123c9fcaad011d61465fc45ccedd319e6c8,?_⟩,?_,?_,?_,?_⟩
  all_goals decide +kernel
