import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourCappedReservationObstruction

/-!
# ef1_four_empty_comparisons_obstruction

Topic: fair_division   Node: 59be6c0bdf54

Provenance: helper lemma. Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. AFTD experiments 79608 and 79610 test a strengthening suggested by the common sign method.

There are four valuation tables, encoded by one byte per bundle of six items, for which all four agents value each of the first four singletons strictly below empty and each of the last two strictly above empty. A complete EF1 allocation with no bundle larger than four exists. There is no such allocation in which at least three agents can certify every comparison with another agent through empty. A comparison through empty requires the own bundle to be worth at least empty and the rival bundle at most empty after at most one deletion total. Ordinary EF1 requires only that the own bundle be worth at least the rival after at most one deletion total. The deletion may vary by comparison.
-/

namespace EfThroughEmpty

/-- One word per observer. Byte x of the word scores the six-bit bundle x. -/
abbrev Profile := ℕ × ℕ × ℕ × ℕ

/-- The four low singletons have masks 1, 2, 4, 8.
The two high singletons have masks 16, 32. -/
def signs (u : ℕ) : Bool :=
  let t := EfCapReserve.value u 0
  decide (EfCapReserve.value u 1 < t ∧ EfCapReserve.value u 2 < t ∧ EfCapReserve.value u 4 < t ∧ EfCapReserve.value u 8 < t ∧
          t < EfCapReserve.value u 16 ∧ t < EfCapReserve.value u 32)

def common (r : Profile) : Bool :=
  signs r.1 && signs r.2.1 && signs r.2.2.1 && signs r.2.2.2

/-- Test each singleton contained in a mask of size at most four.
After clearing the first bit at most three remain. -/
def oneOfFour (x : ℕ) (test : ℕ → Bool) : Bool :=
  x != 0 && (test (x - EfCapReserve.peel x) || EfCapReserve.one (EfCapReserve.peel x) test)

def compareOne (u x y : ℕ) : Bool :=
  Nat.ble (EfCapReserve.value u y) (EfCapReserve.value u x) ||
  oneOfFour x (fun g => Nat.ble (EfCapReserve.value u y) (EfCapReserve.value u (x-g))) ||
  oneOfFour y (fun g => Nat.ble (EfCapReserve.value u (y-g)) (EfCapReserve.value u x))

def ordinary (u x y z w : ℕ) : Bool :=
  compareOne u x y && compareOne u x z && compareOne u x w

/-- Every rival is compared through the empty bundle. If the owner's
score is below empty, the single deletion must be spent on the owner's
bundle. Otherwise it can be spent on the rival in each comparison. -/
def through (u x y z w : ℕ) : Bool :=
  let t := EfCapReserve.value u 0
  let low := fun a => Nat.ble (EfCapReserve.value u a) t
  let lower := fun a => low a || oneOfFour a (fun g => low (a-g))
  if Nat.ble t (EfCapReserve.value u x) then lower y && lower z && lower w
  else low y && low z && low w && oneOfFour x (fun g => Nat.ble t (EfCapReserve.value u (x-g)))

/-- Each agent gets at most four items. In the stronger test at least
three agents must be able to make every comparison through empty. -/
def check (r : Profile) (strong : Bool) (a b c d : ℕ) : Bool :=
  EfCapReserve.small (EfCapReserve.peel a) && EfCapReserve.small (EfCapReserve.peel b) && EfCapReserve.small (EfCapReserve.peel c) && EfCapReserve.small (EfCapReserve.peel d) &&
  (if strong then
    let A := through r.1 a b c d
    let B := through r.2.1 b a c d
    let C := through r.2.2.1 c a b d
    let D := through r.2.2.2 d a b c
    (A && B && C && ordinary r.2.2.2 d a b c) ||
    (A && B && D && ordinary r.2.2.1 c a b d) ||
    (A && C && D && ordinary r.2.1 b a c d) ||
    (B && C && D && ordinary r.1 a b c d)
   else ordinary r.1 a b c d && ordinary r.2.1 b a c d &&
     ordinary r.2.2.1 c a b d && ordinary r.2.2.2 d a b c)

/-- For each item try all four possible owners. -/
def visitAll (r : Profile) (strong : Bool) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], a, b, c, d => check r strong a b c d
  | g :: gs, a, b, c, d =>
    visitAll r strong gs (a+g) b c d || visitAll r strong gs a (b+g) c d ||
    visitAll r strong gs a b (c+g) d || visitAll r strong gs a b c (d+g)

def admits (r : Profile) (strong : Bool) : Bool :=
  visitAll r strong [1,2,4,8,16,32] 0 0 0 0

/-- Ascending ranks from experiment 79610. Entries for subsets
larger than the size cap are immaterial and set to zero. -/
def table : Profile :=
  (0x29002316260028221b2125271400352d3033322c2f372b2e243431363800011f020b11100417000d050f03072a090c13150e191c180a1d1a121e080620,
   0x3800242821003723201e261f27002d35332f3132342b2c2229302e3625000c071c0e16170403080a0b1409012a00021019131b1a1506051812110f0d1d,
   0x2a00263837002328242122252700363332311a1c1f2c2d2f292e303534000a061216171e08010d020e1d0c042b000510110f030b141509191b18071320,
   0x3800232928002426272213250c002c35332e2d321e312b2f17303634370020080f160e11020d151f0319011b2a001c0a05181d141a0b12071004090621)

end EfThroughEmpty

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem ef1_four_empty_comparisons_obstruction :
    ∃ r : EfThroughEmpty.Profile, EfThroughEmpty.common r = true ∧
      EfThroughEmpty.admits r false = true ∧ EfThroughEmpty.admits r true = false := by
  refine ⟨EfThroughEmpty.table, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  decide +kernel
