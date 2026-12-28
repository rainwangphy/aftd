import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourPivotStarObstruction

/-!
# ef1_four_direct_edges_cycle

Topic: fair_division   Node: a4cd48ac4061

Provenance: helper lemma. IN-3257 for OP-4560, Open Question 1 in Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves existence for three agents. Step toward ef1_four_vacancy_second_round and ef1_arbitrary_valuations_four_agents. Finite test of the proposed edge filling in the shared parity argument. Uses the flag definitions of ef1_four_pivot_star_obstruction.

For three strict orders on the 128 states of four fixed bases and five mobile markers, there need not be a seating with two covered occupied labels even when direct edge choices give a nonzero cycle. Compute the union of the shortenings of all possible spares and allow one mobile deletion total in each comparison. On axes 02,02,02,02,01, use the repeated or missing favorite for the lower parity at every three-face. At each odd root a spare with zero new arrivals is possible using pending-only comparison deletions, and choose the smallest current first-observer score among them. Xor these label masks over the eight facets of each four-face. Of the ten results, only masks 12, 9 and 5 occur once each as nonzero masks. The direct edges joining each pair thus form the triangle 023.
-/

namespace EfCycleGap
open EfStarEx
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

/-- A rank for each of the 4 × 32 states. -/
def rank (u x : ℕ) : ℕ := (u >>> (7*x)) % 128

def strictRank (u : ℕ) : Prop :=
  ∃ v : ℕ, (List.range 128).all (fun x => rank v (rank u x) == x) = true

def start : Board := (0,32,64,96)

def ax : List Axis := [(1,2),(2,2),(4,2),(8,2),(16,1)]

def ends : List Axis → List (List Axis)
  | [] => [[]]
  | i::t =>
    let ss := ends t
    ss.map ((i.1,0) :: ·) ++ ss.map (i :: ·)


def complete (r : Board) : List Axis → List Board
  | [] => [r]
  | i::t => [0,1,2,3].flatMap fun j => complete (put r (i.1,j)) t

def entries (r : Board) : List ℕ := [r.1,r.2.1,r.2.2.1,r.2.2.2]

def atSlot (r : Board) (i : ℕ) : ℕ :=
  if i = 0 then r.1 else if i = 1 then r.2.1 else if i = 2 then r.2.2.1 else r.2.2.2

/-- Retain the bundle or delete one marker arriving since state a. -/
def shortList (a x : ℕ) : List ℕ :=
  x :: (([1,2,4,8,16].filter fun i => ((x-a) &&& i) != 0).map (x - ·))

def accepts (v : ℕ) (r p : Board) (x : ℕ) : Bool :=
  let vx := rank v x
  let o := shortList (atSlot r (x/32)) x
  let bestOwn := (o.map (rank v)).foldl max 0
  (entries p).all fun y =>
    decide (rank v y ≤ bestOwn) ||
    (shortList (atSlot r (y/32)) y).any fun z => decide (rank v z ≤ vx)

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

def maskOf (x : ℕ) := (shortList (x/32*32) x).foldl (fun s y => s ||| (1 <<< y)) 0

def lows (u v w : ℕ) : ℕ :=
  (complete start ax).foldl (fun s p =>
    (offers u v w p).foldl (fun t j => t ||| maskOf (atSlot p j)) s) 0

def fails (u v w s : ℕ) : Bool :=
  (complete start ax).all fun p =>
    (offers u v w p).isEmpty || decide (((entries p).filter fun x => (maskOf x &&& s) != 0).length ≤ 2)

def favSlot (u : ℕ) (p : Board) : ℕ :=
  ((entries p).foldl (fun a b => if rank u a < rank u b then b else a) p.1) / 32

def lower (u v w : ℕ) (p : Board) : ℕ :=
  let x := favSlot u p
  let y := favSlot v p
  let z := favSlot w p
  if x = y ∨ x = z then x else if y = z then y else 6-(x+y+z)

/-- On every needed face the minimum number of arrivals is zero.
Return 4 when no such spare exists. -/
def upper (u v w : ℕ) (r : Board) (xs : List Axis) : ℕ :=
  let can (i : ℕ) := (complete r xs).any fun p =>
    atSlot p i == atSlot r i && canSpare u v w r p i
  slots.foldl (fun i j =>
    if i == 4 || decide (rank u (atSlot r j) < rank u (atSlot r i)) then
      if can j then j else i
    else i) 4


def selectOne : List Axis → List (Axis × List Axis)
  | [] => []
  | i::t => (i,t) :: (selectOne t).map fun (j,l) => (j,i::l)

/-- A four-dimensional face specified by one frozen item and its destination. -/
def facets (r : Board) (axes : List Axis) : List (Board × List Axis) :=
  (selectOne axes).flatMap fun (i,l) => [(put r (i.1,0),l),(put r i,l)]

/-- Sum over all 48 flags of the three-dimensional face. -/
def active (u v w : ℕ) (p : Board) (xs : List Axis) : Bool :=
  ((ends xs).map (count (lower u v w) p)).sum % 2 == 1

/-- Xor the labels at active roots. The second field checks that every
contributing root has a zero-arrival spare. -/
def demand (u v w : ℕ) (r : Board) (xs : List Axis) : ℕ × Bool :=
  (facets r xs).foldl (fun acc a =>
    if active u v w a.1 a.2 then
      let z := upper u v w a.1 a.2
      (acc.1 ^^^ (1 <<< z), acc.2 && decide (z < 4))
    else acc) (0,true)

def boundaryData (u v w : ℕ) : List (ℕ × Bool) :=
  (facets start ax).map fun (r,l) => demand u v w r l

def U : ℕ := 0x454672f27686172b14499583888521820ae39fc696f8184185aac223a72320af7cf921f3ddb1e811cd03fb5124f8877c204bb0a1f85d8d8baafe4e26f6dcf44dbd54cf51a5bdbcd6ffe941f1b84ef1df18736b34eb72cd8e14010fddaf43accc5981db770d27d9f2a825ab4a9aec1900
def V : ℕ := 0x9dd350ea468b927c74c916618203f47ed8fe26cb10f6712135e1c2824480551f343e98b97b023f8e13b4d3945cfbe33125af9b0b2c6a1314fdbdfbb1b32344b12a4ba81cdbd46d2f242b3363bc8b5a44382e7fd510780abe1ad4b1d99f415f0856ae12d7bdaa6f76b0dd77aaae5d9600
def W : ℕ := 0xf5c79a1afa0d0f80754a5a04c88349b792ce05cd8eb4e080d3e48b02453dd7f8986e198fe3a85f999581913a64651eee878791a84fab401885defb2b2d9a3cd7b9cef4ebd8c17f8eab3d5daf3dc18adcd4cb983be881bcbcf58609fc1ac0aa9251953997ccaa7b28883da690b8af9514
def S : ℕ := 0x1130117000100010000000000010001

end EfCycleGap

set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

open EfCycleGap in
theorem ef1_four_direct_edges_cycle :
    ∃ u v w s : ℕ, strictRank u ∧ strictRank v ∧ strictRank w ∧
      lows u v w = s ∧ fails u v w s = true ∧
      boundaryData u v w = [0,0,0,0,12,9,0,0,5,0].map (fun x => (x,true)) := by
  refine ⟨U,V,W,S,⟨0xd4b27e7b6cebc9ad08fb8b56521b6c5c7c62c18295144c4dd52f06ee5abc71e75e8e9c0685fcebe33f1a99f513462adedea4cbb4b470f6d37c2d8264a51ca877557202204902f9b31f3c4d42084ede3cdc1fec48895256b8347a64f1a3bc5f61f8ef31cb4f98173ae5559b861a064800,?_⟩,⟨0x42fecd3cfbed931a082fe640f59b7c1c49735f67952d1a72d87262d59758357da315b78e9903017eee5a99fd53a5cd9aa552e53b848b11b37bdc52878d115262bc750e710c08c6408813810cc2a306465a97c95edc7bb66d5ebad8f3a4a40c9e3a68d9f1dca9b7479fc5cb0f1e180e80,?_⟩,⟨0xb85e1d395fc6d67caaa9ffbb7f6b68db70a6eac37a37487465c9ad277aa64d94b9dd95f66969316144f3bd3924d383094faf301db8efd8775e094384175ae63aea2b958f18a1648a16ca207acb668fa6f237fe1ec61fb0fd3e6c40d584800e58b8e5f1a32190850c08905aa44e182841,?_⟩,?_,?_,?_⟩
  all_goals decide +kernel
