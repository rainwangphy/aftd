import AFTD.Prelude

/-!
# ef1_four_capped_reservation_obstruction

Topic: fair_division   Node: b490c8ee835d

Provenance: helper lemma. Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Six-item obstruction to the common partial partition approach for OP-4560. This is a constraint on reservations and final sizes.

There exist three rankings encoded as natural numbers with one byte per bundle of six items for which EfCapReserve.hasRoot returns false. This tests every partial four-slot partition with zero to three items unplaced. For each requested spare slot one may choose a different placement of those items into distinct slots and a different matching of the three observers to the other slots. No final slot may have more than three items. The spare must stay unchanged if two or three items were missing. All three observers must satisfy one-deletion EF1 against every slot. No single partial partition allows all four reservations.
-/

namespace EfCapReserve

/-- Bundles are six-bit masks. Byte x gives the value of bundle x.
The three words describe the three known observers. -/
abbrev Ranks := ℕ × ℕ × ℕ

def value (u x : ℕ) : ℕ := (u >>> (8*x)) % 256

/-- Clear the least set bit. -/
def peel (x : ℕ) : ℕ := x &&& (x-1)

def small (x : ℕ) : Bool := peel (peel (peel x)) == 0

/-- Try each nonzero singleton mask in a bundle of size at most three. -/
def one (x : ℕ) (test : ℕ → Bool) : Bool :=
  let y := peel x
  let z := peel y
  x != 0 && (test (x-y) || (y != 0 && (test (y-z) || (z != 0 && test z))))

/-- The slots are disjoint. One may delete from either slot, once in total. -/
def passes (u a b : ℕ) : Bool :=
  Nat.ble (value u b) (value u a) ||
  one a (fun g => Nat.ble (value u b) (value u (a-g))) ||
  one b (fun g => Nat.ble (value u (b-g)) (value u a))

def accepts (u a x b c : ℕ) : Bool :=
  passes u a x && passes u a b && passes u a c

/-- Reserve x. For each choice of the observer in a, try both orders
of the other two observers on b and c. -/
def seats (r : Ranks) (x a b c : ℕ) : Bool :=
  let A := fun u => accepts u a x b c
  let B := fun u => accepts u b x a c
  let C := fun u => accepts u c x a b
  let mates := fun u v => (B u && C v) || (B v && C u)
  (A r.1 && mates r.2.1 r.2.2) ||
  (A r.2.1 && mates r.1 r.2.2) ||
  (A r.2.2 && mates r.1 r.2.1)

/-- The missing singletons i,j,k are padded with zeros. Each goes
to a different unreserved slot. With just one missing item we
additionally allow it to go to the reserved slot itself. -/
def refill (r : Ranks) (x a b c i j k : ℕ) : Bool :=
  let fill := fun g h l =>
    small (a+g) && small (b+h) && small (c+l) && seats r x (a+g) (b+h) (c+l)
  let z := i+j+k
  if z == 0 then seats r x a b c
  else if peel z == 0 then
    (small (x+z) && seats r (x+z) a b c) || fill z 0 0 || fill 0 z 0 || fill 0 0 z
  else fill i j k || fill i k j || fill j i k || fill j k i || fill k i j || fill k j i

/-- In the partial board first reserve its largest slot, breaking
ties by the numerical mask. At least three items are already placed,
so this maximum is nonempty and unique. -/
def key (x : ℕ) : ℕ :=
  if x == 0 then 0 else if peel x == 0 then 64+x
  else if peel (peel x) == 0 then 128+x else 192+x

/-- A completion for x is already known. Test the three remaining
reservations, redistributing the missing items and seating the observers
independently each time. -/
def remaining (r : Ranks) (x a b c i j k : ℕ) : Bool :=
  key a < key x && key b < key x && key c < key x &&
    refill r a x b c i j k && refill r b x a c i j k && refill r c x a b i j k

/-- Enumerate partial boards backwards from a successful completion
with x reserved. Remove zero or one item from each of the other three
slots. The additional possibility is to remove one item from x alone.
This gives every possible predecessor for this reservation. -/
def contract (r : Ranks) (x a b c : ℕ) : Bool :=
  let cut := fun (y : ℕ) (p : ℕ → Bool) => p 0 || one y p
  x != 0 && seats r x a b c &&
    (cut a (fun i => cut b (fun j => cut c (fun k =>
        remaining r x (a-i) (b-j) (c-k) i j k))) ||
     one x (fun i => remaining r (x-i) a b c i 0 0))

/-- Place each item into an occupied slot or the first empty slot.
This enumerates all complete partitions up to renaming slots. At a
capped leaf any of the four slots can be the initial reservation. -/
def visit (r : Ranks) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], a, b, c, d =>
    small a && small b && small c && small d &&
      (contract r a b c d || contract r b a c d ||
       contract r c a b d || contract r d a b c)
  | g :: rest, a, b, c, d =>
    visit r rest (a+g) b c d ||
    (a != 0 && visit r rest a (b+g) c d) ||
    (b != 0 && visit r rest a b (c+g) d) ||
    (c != 0 && visit r rest a b c (d+g))

def hasRoot (r : Ranks) : Bool := visit r [1,2,4,8,16,32] 0 0 0 0

/-- Experiment 83706. The unused entries for bundles larger than three
are filled with zero. -/
def exampleRanks : Ranks :=
  (0x1d0000001c001a181e0000000600030c1b0008020b1609012000000025002321240029220f2728261f0000071705131411041512100e0d0a19,
   0x700000021001e232400000006001809040005020f081114010000001d001c1f26001b222720282529000300150e1913171012160c0d0a0b1a,
   0x1d0000001c001a191f00000002000b0a1e000001090507082000000027001b26230022252824212910000f110612040318160e1514130c0d17)

end EfCapReserve

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

open EfCapReserve in
theorem ef1_four_capped_reservation_obstruction :
    ∃ r : Ranks, hasRoot r = false := by
  refine ⟨exampleRanks,?_⟩
  decide +kernel
