import AFTD.Prelude

/-!
# quartic_five_turn_pfaffian_example

Topic: graphs   Node: 21559880c739

Provenance: helper lemma. OP-3798, IN-2355. Check the endpoint masks on deleting one vertex of K5, as in In2339/Plan.md. The parity of the three products can vanish even when two products are one.

Use the six edges of K4 in lexicographic order, bit zero first. Enumerate three-edge masks whose graph and complement are connected. For indices i and j, count these masks containing edges 0, i and j separately by their odd-degree vertex sets. Reduce the six counts modulo two. Sum the three ordinary products of the resulting bits for complementary pairs of two-element sets. There are twelve masks before the edge restrictions. The sum is two for i=j=0 and is even for every pair of indices in the range zero through five.
-/

set_option maxHeartbeats 4500000
set_option maxRecDepth 3900
namespace Q3798Harvest

def masks : Nat → Nat → List Nat
  | _, 0 => [0]
  | 0, _+1 => []
  | m+1, k+1 => masks m (k+1) ++ (masks m k).map (fun x => x ||| 2^m)

def reaches (S : List Nat) (x : Nat) : Bool :=
  let step := fun a s => if a &&& s == 0 then a else a ||| (x &&& s)
  let a := S.foldl (fun r _ => S.foldl step r) (x &&& S.headD 0)
  S.all (fun s => a &&& s != 0)

def treePairs (S : List Nat) (k : Nat) :=
  (masks (2*k) k).filter fun x => reaches S x && reaches S ((2^(2*k)-1) ^^^ x)

def kfour : List Nat := [7,25,42,52]
def paths := treePairs kfour 3

def oddBit (x s : Nat) : Nat :=
  let y := x &&& s
  (y ^^^ (y >>> 1) ^^^ (y >>> 2) ^^^ (y >>> 3) ^^^ (y >>> 4) ^^^ (y >>> 5)) &&& 1

def ends (x : Nat) :=
  oddBit x 7 + 2*oddBit x 25 + 4*oddBit x 42 + 8*oddBit x 52

def products (i j : Nat) :=
  let a := 1 ||| 2^i ||| 2^j
  let cnt := fun b => (paths.filter fun x => x &&& a == a && ends x == b).length % 2
  cnt 3 * cnt 12 + cnt 5 * cnt 10 + cnt 6 * cnt 9
end Q3798Harvest

open Q3798Harvest in
theorem quartic_five_turn_pfaffian_example :
    paths.length = 12 ∧ products 0 0 = 2 ∧
    ∀ i j : Fin 6, products i.val j.val % 2 = 0 := by decide +kernel
