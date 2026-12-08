import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056CyclicTableOneLiftObstruction
import AFTD.Kb.Tcs.Op1056PenultimateCounterexampleSmallBox
import AFTD.Kb.Tcs.Op1056LargestOnlyCarryOneLiftObstruction
import AFTD.Kb.Tcs.Op1056MixedRepetitionBudgetObstruction
import AFTD.Kb.Tcs.Op1056RepeatedMinimumObstruction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op1056TightPenultimateSquareCriterion
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Op1056LargeAlphabetPenultimateObstruction

/-!
# op1056_penultimate_from_finite_code_certificates

Topic: combinatorics   Node: ccf786a3005b

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Use the one-lift small box and the first admissible prime from a fixed list. Enumerate nonincreasing residual digits with rigorous budget and small-alphabet pruning. Every accepted leaf supplies a repeated-alphabet obstruction, a reverse checksum, or an order-preserving restriction of a valid signed cyclic table.

Assume every two-check table in the specified finite bank is valid and the specified exhaustive Boolean computation succeeds for every information dimension from 4 through 62. For every n≥4 and nondecreasing list of n+2 alphabet sizes at least two, write B for the sum of the first n sizes minus one each. If the penultimate size d is at most B and the last size q is at least B+d, some positive graph power of the Cartesian product of these complete graphs is not well-covered.
-/

namespace WCPCyclicTable

def c00 : Code := ⟨5,35,#[(2,1,10), (2,1,13), (2,1,17), (2,1,26), (3,1,9), (3,1,11), (3,1,14), (3,1,15), (3,1,18), (3,1,19), (3,1,20), (3,1,21), (3,1,22), (3,1,24), (3,1,25), (3,1,28), (3,1,30), (3,1,33), (3,1,34), (3,2,19), (3,2,27), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (4,1,8), (4,1,12), (5,1,1), (5,1,2), (5,1,3)]⟩

def c01 : Code := ⟨4,29,#[(2,1,16), (2,1,19), (2,1,24), (2,1,25), (3,1,9), (3,1,13), (3,1,15), (3,1,18), (3,1,21), (4,1,1), (4,1,2), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (4,1,10), (4,1,12)]⟩

def c02 : Code := ⟨4,53,#[(2,1,28), (2,1,31), (2,1,34), (2,1,37), (3,1,15), (3,1,16), (3,1,18), (3,1,19), (3,1,21), (3,1,22), (3,1,24), (3,1,25), (3,1,27), (3,1,30), (3,1,33), (3,1,36), (3,1,39), (4,1,1), (4,1,2), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (4,1,8), (4,1,9), (4,1,10), (4,1,11), (4,1,12), (4,1,13)]⟩

def c03 : Code := ⟨4,19,#[(2,1,11), (2,1,15), (2,1,17), (2,1,18), (3,1,5), (3,1,6), (3,1,9), (3,1,12), (4,1,1), (4,1,2), (4,1,3), (4,1,4), (4,1,8)]⟩

def c04 : Code := ⟨4,41,#[(2,1,22), (2,1,25), (2,1,27), (2,1,28), (3,1,9), (3,1,10), (3,1,11), (3,1,12), (3,1,13), (3,1,14), (3,1,15), (3,1,16), (3,1,18), (3,1,19), (3,1,21), (3,1,24), (4,1,1), (4,1,2), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (4,1,8)]⟩

def c05 : Code := ⟨4,65,#[(2,1,33), (2,1,34), (2,1,35), (2,1,36), (3,1,10), (3,1,11), (3,1,12), (3,1,13), (3,1,14), (3,1,15), (3,1,16), (3,1,17), (3,1,18), (3,1,19), (3,1,20), (3,1,21), (3,1,22), (3,1,23), (3,1,24), (3,1,25), (3,1,26), (3,1,27), (3,1,28), (3,1,29), (3,1,30), (3,1,31), (3,1,32), (4,1,1), (4,1,2), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (4,1,8), (4,1,9)]⟩

def c06 : Code := ⟨4,13,#[(2,1,8), (3,1,6), (3,1,9), (4,1,1), (4,1,2), (4,1,3), (4,1,5)]⟩

def c07 : Code := ⟨5,29,#[(2,1,7), (2,1,10), (2,1,20), (2,1,23), (3,1,11), (3,1,12), (3,1,14), (3,1,15), (3,1,16), (3,1,18), (3,1,19), (3,1,22), (3,1,24), (3,1,27), (3,1,28), (4,1,6), (4,1,8), (5,1,1), (5,1,2), (5,1,3), (5,1,4), (5,1,5)]⟩

def c08 : Code := ⟨5,41,#[(2,1,13), (2,1,16), (2,1,19), (2,1,32), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,12), (3,1,14), (3,1,15), (3,1,17), (3,1,18), (3,1,20), (3,1,21), (3,1,22), (3,1,23), (3,1,24), (3,1,25), (3,1,26), (3,1,27), (3,1,28), (3,1,29), (3,1,30), (3,1,31), (3,1,34), (3,1,36), (3,1,39), (3,1,40), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (5,1,1), (5,1,2)]⟩

def c09 : Code := ⟨3,15,#[(2,1,6), (2,1,12), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,8), (3,1,10)]⟩

def c10 : Code := ⟨4,33,#[(2,1,17), (2,1,18), (2,1,19), (2,1,20), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,12), (3,1,13), (3,1,14), (3,1,15), (3,1,16), (4,1,1), (4,1,2)]⟩

def c11 : Code := ⟨3,27,#[(2,1,10), (2,1,12), (2,1,20), (2,1,24), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,14), (3,1,16), (3,1,18)]⟩

def c12 : Code := ⟨3,21,#[(2,1,8), (2,1,20), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,12), (3,1,14), (3,1,16)]⟩

def c13 : Code := ⟨4,55,#[(2,1,29), (2,1,32), (2,1,35), (2,1,36), (3,1,12), (3,1,13), (3,1,14), (3,1,15), (3,1,16), (3,1,17), (3,1,18), (3,1,19), (3,1,20), (3,1,21), (3,1,23), (3,1,24), (3,1,26), (3,1,27), (3,1,30), (3,1,33), (4,1,1), (4,1,2), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (4,1,8), (4,1,9), (4,1,10), (4,1,11)]⟩

def c14 : Code := ⟨5,35,#[(2,1,10), (2,1,13), (2,1,17), (2,1,23), (3,1,9), (3,1,11), (3,1,15), (3,1,18), (3,1,19), (3,1,20), (3,1,21), (3,1,22), (3,1,24), (3,1,25), (3,1,28), (3,1,30), (3,1,33), (3,1,34), (3,2,19), (3,2,27), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (4,1,8), (4,1,12), (4,1,14), (5,1,1), (5,1,2)]⟩

def c15 : Code := ⟨3,9,#[(2,1,4), (2,1,8), (3,1,1), (3,1,2), (3,1,3), (3,1,6)]⟩

def c16 : Code := ⟨4,45,#[(2,1,23), (2,1,24), (2,1,25), (2,1,26), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,12), (3,1,13), (3,1,14), (3,1,15), (3,1,16), (3,1,17), (3,1,18), (3,1,19), (3,1,20), (3,1,21), (3,1,22), (4,1,1), (4,1,2)]⟩

def c17 : Code := ⟨5,35,#[(2,1,10), (2,1,16), (2,1,26), (2,2,27), (3,1,8), (3,1,9), (3,1,11), (3,1,12), (3,1,14), (3,1,17), (3,1,18), (3,1,20), (3,1,21), (3,1,22), (3,1,24), (3,1,25), (3,1,28), (3,1,30), (3,1,33), (3,1,34), (3,2,3), (3,2,11), (3,2,19), (4,1,6), (4,1,7), (5,1,1), (5,1,2), (5,1,3), (5,1,4), (5,1,5)]⟩

def c18 : Code := ⟨5,35,#[(2,1,10), (2,1,16), (2,1,26), (2,1,29), (3,1,8), (3,1,9), (3,1,11), (3,1,12), (3,1,14), (3,1,15), (3,1,17), (3,1,18), (3,1,19), (3,1,20), (3,1,21), (3,1,22), (3,1,24), (3,1,25), (3,1,28), (3,1,30), (3,1,33), (3,1,34), (3,2,11), (3,2,19), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (5,1,1), (5,1,2), (5,1,3)]⟩

def c19 : Code := ⟨5,16,#[(2,1,5), (2,1,8), (2,1,11), (2,1,13), (3,1,4), (3,1,6), (3,2,1), (4,1,2), (4,1,3), (4,1,7), (4,2,3), (5,1,1)]⟩

def c20 : Code := ⟨3,33,#[(2,1,12), (2,1,14), (2,1,16), (2,1,24), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,18), (3,1,20), (3,1,22)]⟩

def c21 : Code := ⟨3,39,#[(2,1,16), (2,1,18), (2,1,28), (2,1,36), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,12), (3,1,13), (3,1,20), (3,1,22), (3,1,24), (3,1,26), (3,1,32)]⟩

def c22 : Code := ⟨3,51,#[(2,1,20), (2,1,24), (2,1,44), (2,1,48), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,12), (3,1,13), (3,1,14), (3,1,15), (3,1,16), (3,1,17), (3,1,26), (3,1,28), (3,1,32), (3,1,34), (3,1,36), (3,1,40), (3,1,42)]⟩

def c23 : Code := ⟨4,67,#[(2,1,34), (2,1,35), (2,1,36), (2,1,37), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,12), (3,1,13), (3,1,14), (3,1,15), (3,1,16), (3,1,17), (3,1,18), (3,1,19), (3,1,20), (3,1,21), (3,1,22), (3,1,23), (3,1,24), (3,1,25), (3,1,26), (3,1,27), (3,1,28), (3,1,29), (3,1,30), (3,1,31), (3,1,32), (3,1,33), (4,1,1), (4,1,2), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7)]⟩

def c24 : Code := ⟨3,12,#[(2,1,7), (2,1,9), (3,1,1), (3,1,3), (3,1,4), (3,1,5), (3,1,8)]⟩

def c25 : Code := ⟨3,19,#[(2,1,8), (2,1,16), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,10), (3,1,12)]⟩

def c26 : Code := ⟨4,21,#[(2,1,11), (2,1,12), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (4,1,1), (4,1,2)]⟩

def c27 : Code := ⟨3,45,#[(2,1,16), (2,1,20), (2,1,22), (2,1,32), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,12), (3,1,13), (3,1,14), (3,1,15), (3,1,24), (3,1,26), (3,1,28), (3,1,30), (3,1,36)]⟩

def c28 : Code := ⟨3,57,#[(2,1,20), (2,1,24), (2,1,28), (2,1,48), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,12), (3,1,13), (3,1,14), (3,1,15), (3,1,16), (3,1,17), (3,1,18), (3,1,19), (3,1,30), (3,1,32), (3,1,36), (3,1,38), (3,1,40), (3,1,44), (3,1,46)]⟩

def c29 : Code := ⟨5,35,#[(2,1,10), (2,1,13), (2,1,16), (2,1,26), (3,1,9), (3,1,11), (3,1,12), (3,1,14), (3,1,15), (3,1,17), (3,1,18), (3,1,20), (3,1,21), (3,1,22), (3,1,24), (3,1,25), (3,1,28), (3,1,30), (3,1,33), (3,1,34), (3,2,3), (3,2,19), (4,1,5), (4,1,6), (4,1,7), (4,1,8), (5,1,1), (5,1,2), (5,1,3), (5,1,4)]⟩

def c30 : Code := ⟨5,39,#[(2,1,9), (2,1,12), (2,1,18), (2,1,21), (3,1,11), (3,1,13), (3,1,14), (3,1,16), (3,1,17), (3,1,19), (3,1,20), (3,1,23), (3,1,26), (3,1,28), (3,1,31), (3,1,32), (3,1,34), (3,1,37), (3,1,38), (4,1,2), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (4,1,8), (4,1,10), (4,1,25), (4,2,5), (5,1,1)]⟩

def c31 : Code := ⟨5,35,#[(2,1,10), (2,1,13), (2,1,23), (2,1,26), (3,1,9), (3,1,11), (3,1,12), (3,1,14), (3,1,15), (3,1,17), (3,1,18), (3,1,19), (3,1,20), (3,1,21), (3,1,22), (3,1,24), (3,1,25), (3,1,28), (3,1,30), (3,1,33), (3,1,34), (3,2,19), (3,2,27), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (4,1,8), (5,1,1), (5,1,2)]⟩

def c32 : Code := ⟨5,41,#[(2,1,10), (2,1,13), (2,1,16), (2,1,19), (3,1,8), (3,1,9), (3,1,11), (3,1,12), (3,1,14), (3,1,15), (3,1,17), (3,1,18), (3,1,20), (3,1,21), (3,1,22), (3,1,23), (3,1,24), (3,1,25), (3,1,26), (3,1,27), (3,1,28), (3,1,29), (3,1,30), (3,1,31), (3,1,33), (3,1,34), (3,1,36), (3,1,39), (3,1,40), (4,1,2), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (5,1,1)]⟩

def c33 : Code := ⟨3,21,#[(2,1,8), (2,1,10), (2,1,16), (2,1,20), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,12), (3,1,14)]⟩

def c34 : Code := ⟨3,29,#[(2,1,12), (2,1,28), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,16), (3,1,20), (3,1,22), (3,1,24)]⟩

def c35 : Code := ⟨3,35,#[(2,1,12), (2,1,16), (2,1,24), (2,1,32), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,18), (3,1,20), (3,1,22), (3,1,28)]⟩

def c36 : Code := ⟨3,49,#[(2,1,20), (2,1,22), (2,1,24), (2,1,36), (3,1,1), (3,1,2), (3,1,3), (3,1,4), (3,1,5), (3,1,6), (3,1,7), (3,1,8), (3,1,9), (3,1,10), (3,1,11), (3,1,12), (3,1,13), (3,1,14), (3,1,15), (3,1,16), (3,1,26), (3,1,28), (3,1,30), (3,1,32), (3,1,40)]⟩

def c37 : Code := ⟨5,39,#[(2,1,9), (2,1,12), (2,1,15), (2,1,18), (3,1,11), (3,1,13), (3,1,14), (3,1,16), (3,1,17), (3,1,19), (3,1,20), (3,1,21), (3,1,22), (3,1,23), (3,1,25), (3,1,26), (3,1,28), (3,1,29), (3,1,31), (3,1,32), (3,1,34), (3,1,37), (4,1,2), (4,1,3), (4,1,4), (4,1,5), (4,1,6), (4,1,7), (4,1,8), (4,1,10), (5,1,1)]⟩

def bank : List Code := [c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36, c37]

end WCPCyclicTable

namespace WCPLiftCoverage

open WCPCyclicTable

def modulus (n A : ℕ) : ℕ :=
  ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67].find? (fun p => decide (n+2 ≤ p ∧ A ≤ p))).getD 0

def budget (xs : List ℕ) := (xs.map (fun a => a-1)).sum

def kills (xs : List ℕ) (q : ℕ) : Bool :=
  let k:=xs.count q
  let L:=(xs.filter (· < q)).length
  let T:=q*(q+1)/2
  let m:=(k+T-1)/T
  decide ((L=0 ∧ q < k ∧ (q ≠ 2 ∨ k ≠ 4)) ∨ (0 < m ∧ q*(m+L) < k ∧ k ≤ T*m))

def reverseTest (xs : List ℕ) (d : ℕ) : Bool :=
  let n:=xs.length
  let m:=budget xs+d
  (List.range n).all (fun j => (List.range j).all (fun i =>
    let b:=xs[i]!-1
    let c:=xs[j]!-1
    decide (b+c < d ∨ (j-i)*b+(n-j)*d < m)))

def covers (c : Code) (xs : List ℕ) (d : ℕ) : Bool :=
  c.D ≤ d && c.M ≤ budget xs+d && xs.length ≤ c.rows.size &&
  (List.range xs.length).all (fun i => decide (xs[i]! ≤ c.rows[c.rows.size-xs.length+i]!.1))

def leaf (xs : List ℕ) (d : ℕ) : Bool :=
  let all:=d::xs
  all.any (kills all) || reverseTest xs d || bank.any (fun c => covers c xs d)

-- Select the largest remaining digit next. The accumulator is in increasing order.
def walk (d : ℕ) (A : ℕ) (acc : List ℕ) (U money c2 c3 : ℕ) : ℕ → Bool
  | 0 => leaf acc d
  | r+1 =>
    let left:=r+1
    if money < left ∨ money < 2*left-(4-c2) ∨ money < 3*left-2*(4-c2)-(27-c3) then true
    else (List.range (min U (money-r+1)+1)).all (fun v =>
      if v < 2 ∨ (v=2 ∧ 4-c2 < left) ∨ (v=3 ∧ 31-c2-c3 < left) ∨
          (v=3 ∧ 27 ≤ c3) then true
      else walk d A (v::acc) v (money-(v-1)) (c2+(if v=2 then 1 else 0)) (c3+(if v=3 then 1 else 0)) r)

def sector (n A d : ℕ) : Bool :=
  let p:=modulus n A
  let B:=2*p-d-1
  if d < A ∨ 2*(A-1) < d ∨ p ≤ d ∨ B < (A-1)+d ∨ B < (n-1)+(A-1) then true
  else walk d A [A] A (B-(A-1)) (if A=2 then 1 else 0) (if A=3 then 1 else 0) (n-1)

def dimension (n : ℕ) : Bool :=
  (List.range (max (n+2) 25)).all (fun A => if A < 2 then true else
    (List.range (min (2*A-2) (modulus n A-1)+1)).all (fun d => sector n A d))

end WCPLiftCoverage

namespace WCPLiftCoverage

@[simp] theorem budget_cons (x : ℕ) (xs : List ℕ) : budget (x::xs)=x-1+budget xs := rfl

theorem minima (xs : List ℕ) (lo : ∀ v∈xs,2 ≤ v) :
    xs.length ≤ budget xs ∧ 2*xs.length ≤ budget xs+xs.count 2 ∧
    3*xs.length ≤ budget xs+2*xs.count 2+xs.count 3 := by
  induction xs with
  | nil => simp [budget]
  | cons v xs ih =>
    obtain ⟨a,b,c⟩:=ih (fun x hx => lo x (List.mem_cons_of_mem _ hx))
    have h:=lo v (List.mem_cons_self ..)
    simp only [List.length_cons,budget_cons,List.count_cons]
    by_cases v2 : v=2 <;> by_cases v3 : v=3 <;> simp_all <;> omega

theorem low_count (xs : List ℕ) (lo : ∀ v∈xs,2 ≤ v) :
    (∀ v∈xs,v ≤ 2) → xs.count 2=xs.length := by
  intro hi
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have e : x=2 := by have:=hi x (List.mem_cons_self ..); have:=lo x (List.mem_cons_self ..); omega
    have t:=ih (fun v hv => lo v (List.mem_cons_of_mem _ hv)) (fun v hv => hi v (List.mem_cons_of_mem _ hv))
    simp [e,t]

theorem few_count (xs : List ℕ) (lo : ∀ v∈xs,2 ≤ v) :
    (∀ v∈xs,v ≤ 3) → xs.count 2+xs.count 3=xs.length := by
  intro hi
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have e : x=2 ∨ x=3 := by have:=hi x (List.mem_cons_self ..); have:=lo x (List.mem_cons_self ..); omega
    have t:=ih (fun v hv => lo v (List.mem_cons_of_mem _ hv)) (fun v hv => hi v (List.mem_cons_of_mem _ hv))
    rcases e with rfl|rfl <;> simp [List.count_cons] <;> omega

set_option maxHeartbeats 1200000 in
theorem walk_sound (d A : ℕ) (todo : List ℕ) (acc : List ℕ) (U money c2 c3 : ℕ)
    (order : todo.Pairwise (· ≥ ·)) (low : ∀ v∈todo,2 ≤ v) (high : ∀ v∈todo,v ≤ U)
    (room : budget todo ≤ money) (twos : c2+todo.count 2 ≤ 4) (threes : c3+todo.count 3 ≤ 27)
    (all : walk d A acc U money c2 c3 todo.length=true) : leaf (todo.reverse++acc) d=true := by
  induction todo generalizing acc U money c2 c3 with
  | nil => simpa [walk] using all
  | cons v xs ih =>
    have vv : 2 ≤ v:=low v (List.mem_cons_self ..)
    have vu : v ≤ U:=high v (List.mem_cons_self ..)
    have lx : ∀ y∈xs,2 ≤ y:=fun y hy => low y (List.mem_cons_of_mem _ hy)
    have before := List.pairwise_cons.mp order
    have lim := minima (v::xs) low
    have rest:=minima xs lx
    simp only [List.length_cons] at lim
    have bc : v-1+budget xs  ≤  money:=room
    have m : ¬(money < xs.length+1 ∨ money < 2*(xs.length+1)-(4-c2) ∨
      money < 3*(xs.length+1)-2*(4-c2)-(27-c3)) := by omega
    simp only [List.length_cons,walk,if_neg m,List.all_eq_true] at all
    have vr : v < min U (money-xs.length+1)+1 := by omega
    have take:=all v (List.mem_range.mpr vr)
    have tail2 : v=2 → xs.count 2=xs.length := fun e =>
      low_count xs lx (fun y hy => (before.1 y hy).trans e.le)
    have tail3 : v=3 → xs.count 2+xs.count 3=xs.length := fun e =>
      few_count xs lx (fun y hy => (before.1 y hy).trans e.le)
    have t2:=twos; have t3:=threes
    simp only [List.count_cons] at t2 t3
    have step : ¬(v < 2 ∨ (v=2 ∧ 4-c2 < xs.length+1) ∨ (v=3 ∧ 31-c2-c3 < xs.length+1) ∨
        v=3 ∧ 27 ≤ c3) := by
      by_cases v2 : v=2 <;> by_cases v3 : v=3 <;> simp_all <;> omega
    rw [if_neg step] at take
    have cap2 : c2+(if v=2 then 1 else 0)+xs.count 2 ≤ 4 := by by_cases g:v=2 <;> simp [g] at t2 ⊢ <;> omega
    have cap3 : c3+(if v=3 then 1 else 0)+xs.count 3 ≤ 27 := by by_cases g:v=3 <;> simp [g] at t3 ⊢ <;> omega
    have h:=ih (v::acc) v (money-(v-1)) _ _ before.2 lx before.1 (by omega) cap2 cap3 take
    simpa [List.reverse_cons,List.append_assoc] using h

end WCPLiftCoverage

namespace WCPLiftCoverage

open WCPSquare WCPCyclicTable

theorem countp_ofFn {n : ℕ} (f : Fin n → ℕ) (p : ℕ → Bool) :
    (List.ofFn f).countP p=(Finset.univ.filter (fun i => p (f i)=true)).card := by
  classical
  rw [Finset.card_filter]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,List.countP_cons,ih]
    split_ifs <;> omega

theorem shape_budget {n : ℕ} (b : Fin n → ℕ) :
    budget (List.ofFn b)=∑ i,(b i-1) := by
  simp [budget,List.map_ofFn,List.sum_ofFn,Function.comp_def]

theorem get_shape {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : (List.ofFn b)[i.val]! = b i := by
  rw [getElem!_pos _ _ (by simp [i.isLt])]
  simp

theorem shape_full {n : ℕ} (a : Fin (n+2) → ℕ) :
    List.ofFn a=(List.ofFn (info a))++[check₁ a,check₂ a] := by
  rw [List.ofFn_succ' a,List.ofFn_succ' (fun i => a i.castSucc)]
  simp [List.concat_eq_append,info,check₁,check₂]

theorem repeat_case {n : ℕ} (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a) (fail : check₁ a ≤ ∑ i,(info a i-1))
    (q : ℕ) (mem : q∈check₁ a::List.ofFn (info a)) (yes : kills (check₁ a::List.ofFn (info a)) q) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  let xs:=List.ofFn (info a)
  let d:=check₁ a
  let full:=d::xs
  have hq : 2 ≤ q ∧ q ≤ d := by
    rcases List.mem_cons.mp mem with eq|other
    · subst q; exact ⟨lo _,le_rfl⟩
    · obtain ⟨i,eq⟩:=List.mem_ofFn.mp other
      rw [←eq]; exact ⟨lo _,mono (show i.castSucc.castSucc ≤ (Fin.last n).castSucc from i.isLt.le)⟩
  have top : q < check₂ a := by dsimp [d] at hq; omega
  have below : (full.filter (· < q)).length=(Finset.univ.filter (fun i => a i < q)).card := by
    have dq : ¬check₁ a < q := hq.2.not_gt
    have t:=countp_ofFn a (fun x => decide (x < q))
    rw [shape_full] at t
    simpa [full,xs,d,List.countP_append,List.countP_cons,List.countP_eq_length_filter,top.not_gt,
      top.not_ge,dq,List.filter_cons,add_comm] using t
  have same : full.count q=(Finset.univ.filter (fun i => a i=q)).card := by
    have t:=countp_ofFn a (fun x => x==q)
    rw [shape_full] at t
    simpa [full,xs,d,List.count,List.countP_append,List.countP_cons,top.ne,top.ne',add_comm] using t
  let k:=full.count q
  let L:=(full.filter (· < q)).length
  let T:=q*(q+1)/2
  let m:=(k+T-1)/T
  change decide ((L=0 ∧ q < k ∧ (q ≠ 2 ∨ k ≠ 4)) ∨ (0 < m ∧ q*(m+L) < k ∧ k ≤ T*m))=true at yes
  rcases of_decide_eq_true yes with ⟨low,many,exc⟩|⟨mp,many,room⟩
  · apply op1056_repeated_minimum_obstruction (n+2) q a hq.1 _ (same ▸ many) (same ▸ exc)
    intro i
    by_contra! bad
    have mem : i∈Finset.univ.filter (fun j => a j < q) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩
    have pos:=Finset.card_pos.mpr ⟨i,mem⟩
    change (full.filter (· < q)).length=0 at low
    omega
  · apply op1056_mixed_repetition_budget_obstruction (n+2) q m a hq.1 (fun i => (lo i).trans' (by decide)) mp
    · simpa only [←below,←same] using many
    · rw [←same,Nat.choose_two_right]
      simpa [T,Nat.mul_comm,Nat.add_one_sub_one] using room

theorem reverse_case {n : ℕ} (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a) (fail : check₁ a ≤ ∑ i,(info a i-1))
    (yes : reverseTest (List.ofFn (info a)) (check₁ a)) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  apply op1056_reverse_weight_penultimate_obstruction n a (fun i => lo _) (fun i j le => mono le)
    (fun i => mono (show i.castSucc.castSucc ≤ (Fin.last n).castSucc from i.isLt.le)) fail last (by have e : 2 ≤ check₁ a := lo _; omega)
  intro i j ij bad
  simp only [reverseTest,List.length_ofFn,List.all_eq_true,List.mem_range,decide_eq_true_eq,shape_budget] at yes
  have h:=yes j.val j.isLt i.val (show i.val < j.val from ij)
  rw [get_shape,get_shape] at h
  exact h.resolve_left bad.not_gt

theorem cover_case {n : ℕ} (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i)
    (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a) (fail : check₁ a ≤ ∑ i,(info a i-1))
    (c : Code) (val : valid c) (yes : covers c (List.ofFn (info a)) (check₁ a)) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2) := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,List.length_ofFn,shape_budget,List.all_eq_true,
    List.mem_range] at yes
  obtain ⟨⟨⟨fd,fm⟩,size⟩,all⟩:=yes
  let idx : Fin n ↪o Axis c := OrderEmbedding.ofStrictMono
    (fun i => ⟨c.rows.size-n+i.val,by have:=i.isLt; omega⟩)
    (fun i j lt => by change _+i.val < _+j.val; exact Nat.add_lt_add_left lt _)
  apply op1056_cyclic_table_one_lift_obstruction n a c val idx _ (fun i => lo _) fail (by omega) fd (fm.trans last)
  intro i
  have h:=all i.val i.isLt
  rw [get_shape] at h
  have lim : c.rows.size-n+i.val < c.rows.size := (idx i).isLt
  rw [getElem!_pos c.rows (c.rows.size-n+i.val) lim] at h
  exact h

theorem leaf_sound {n : ℕ} (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a) (fail : check₁ a ≤ ∑ i,(info a i-1))
    (bank_ok : ∀ c∈bank, valid c) (yes : leaf (List.ofFn (info a)) (check₁ a)) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  simp only [leaf,Bool.or_eq_true,List.any_eq_true] at yes
  rcases yes with ((⟨q,mem,rep⟩|rev)|⟨c,mem,good⟩)
  · exact repeat_case a lo mono last fail q mem rep
  · exact fun wc => reverse_case a lo mono last fail rev (wc 2 (by decide))
  · exact fun wc => cover_case a lo last fail c (bank_ok c mem) good (wc 2 (by decide))

end WCPLiftCoverage

namespace WCPLiftCoverage

theorem modulus_bounds (n : Fin 63) (A : Fin 64) (_ : 2 ≤ n.val) (_ : 2 ≤ A.val) :
    (modulus n.val A.val).Prime ∧ n.val+2 ≤ modulus n.val A.val ∧ A.val ≤ modulus n.val A.val := by
  let ps : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67]
  let P (p : ℕ) := decide (n.val+2 ≤ p ∧ A.val ≤ p)
  have H : ∀ p ∈ ps, Nat.Prime p := by decide
  have big : P 67 := by apply decide_eq_true; have := n.isLt; have := A.isLt; omega
  have present : (ps.find? P).isSome := List.find?_isSome.mpr ⟨67,by decide,big⟩
  change ((ps.find? P).getD 0).Prime ∧ _ ≤ (ps.find? P).getD 0 ∧ _ ≤ (ps.find? P).getD 0
  cases eq : ps.find? P with
  | none => simp [eq] at present
  | some p =>
    have yes : P p := List.find?_some eq
    have pass : n.val+2 ≤ p ∧ A.val ≤ p := of_decide_eq_true yes
    exact ⟨H p (List.mem_of_find?_eq_some eq),pass⟩

end WCPLiftCoverage

namespace WCPStable
open WCPSquare WCPShortLift
open WCPLiftCoverage WCPCyclicTable
theorem shape {k : ℕ} (a : Fin ((k+1)+2) → ℕ) (length : 4 ≤ k+1)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a) (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a)
    (fail : check₁ a ≤ ∑ i,(info a i-1)) (sq : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) 2))
    (counts : (Finset.univ.filter (fun i => info a i=2)).card ≤ 4 ∧ (Finset.univ.filter (fun i => info a i=3)).card ≤ 27)
    (small : (Finset.univ.filter (fun i => info a i ≤ 5)).card ≤ 1000000)
    (check : dimension (k+1)=true) : leaf (List.ofFn (info a)) (check₁ a)=true := by
  classical
  let n:=k+1
  let A:=info a (Fin.last k)
  let d:=check₁ a
  let B:=∑ i,(info a i-1)
  let xs:=List.ofFn (fun i : Fin k => info a i.castSucc)
  have allxs : List.ofFn (info a)=xs++[A] := by simpa [xs,A,List.concat_eq_append] using List.ofFn_succ' (info a)
  have bs : B=budget xs+(A-1) := by
    rw [show B=budget (List.ofFn (info a)) from (shape_budget _).symm,allxs]; simp [budget]
  let todo:=xs.reverse
  have len : todo.length=k := by simp [todo,xs]
  have base : 2 ≤ A := lo _
  have Ad : A ≤ d := mono (show (Fin.last k).castSucc.castSucc ≤ (Fin.last (k+1)).castSucc from (Fin.last k).isLt.le)
  have sorted : todo.Pairwise (· ≥ ·) := by
    rw [show todo=xs.reverse from rfl,List.pairwise_reverse]
    apply List.pairwise_ofFn.mpr
    intro i j ij
    exact mono (show i.castSucc.castSucc.castSucc ≤ j.castSucc.castSucc.castSucc from ij.le)
  have low (v : ℕ) (mem : v∈todo) : 2 ≤ v := by
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp (List.mem_reverse.mp mem); exact eq ▸ lo _
  have high (v : ℕ) (mem : v∈todo) : v ≤ A := by
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp (List.mem_reverse.mp mem)
    rw [←eq]; exact mono (show i.castSucc.castSucc.castSucc ≤ (Fin.last k).castSucc.castSucc from i.isLt.le)
  have bm : budget todo=budget xs := by simp [todo,budget]
  have ⟨nn,heads,_,_⟩:=WCPStable.box n (by dsimp [n]; omega) a lo mono fail last sq counts small
  have Ax := heads (Fin.last k)
  change A < max (n+2) 25 at Ax
  have a64 : A < 64 := by omega
  have n63 : n < 63 := by omega
  let p:=modulus n A
  obtain ⟨pr,lp,ap⟩:=modulus_bounds ⟨n,n63⟩ ⟨A,a64⟩ (by dsimp [n]; omega) base
  have maj (i : Fin n) : info a i ≤ A := mono (show i.castSucc.castSucc ≤ (Fin.last k).castSucc.castSucc from Fin.le_last i)
  have d0 : 0 < d:=by omega
  have smallq : check₂ a < 2*p := by
    by_contra! large
    exact prime a (by omega) lo mono fail pr lp (fun i => (maj i).trans ap) large sq
  have ord : Monotone (info a) := fun _ _ le => mono le
  have fits (i : Fin n) : info a i ≤ d := mono (show i.castSucc.castSucc ≤ (Fin.last n).castSucc from i.isLt.le)
  have nonsparse : ¬∀ i j : Fin n,i < j → j.val+1 < n → (info a i-1)+(info a j-1) < d :=
    fun h => op1056_largest_only_carry_one_lift_obstruction n a (fun i => lo _) ord fits fail d0 last h sq
  push_neg at nonsparse
  obtain ⟨i,j,ij,jk,pair⟩:=nonsparse
  have jb : j < Fin.last k := by change j.val < k; dsimp [n] at jk; omega
  have third : Fin.last k∉({i,j}:Finset (Fin n)) := by simp [Ne.symm jb.ne,Ne.symm (ij.trans jb).ne]
  have mass : (A-1)+d ≤ B := by
    have h := Finset.sum_le_sum_of_subset (f:=fun l => info a l-1) (Finset.subset_univ (insert (Fin.last k) ({i,j}:Finset (Fin n))))
    rw [Finset.sum_insert third,Finset.sum_pair ij.ne] at h
    change (A-1)+((info a i-1)+(info a j-1)) ≤ B at h
    omega
  have top : d ≤ 2*A-2 := by have x:=maj i; have y:=maj j; omega
  have count (q : ℕ) : (List.ofFn (info a)).count q=(Finset.univ.filter (fun i => info a i=q)).card := by
    simpa [List.count] using countp_ofFn (info a) (fun x => x==q)
  have c2 : (if A=2 then 1 else 0)+todo.count 2 ≤ 4 := by
    have h:=counts.1; rw [←count,allxs] at h
    by_cases e:A=2 <;> simp_all [todo,List.count_append,add_comm]
  have c3 : (if A=3 then 1 else 0)+todo.count 3 ≤ 27 := by
    have h:=counts.2; rw [←count,allxs] at h
    by_cases e:A=3 <;> simp_all [todo,List.count_append,add_comm]
  change B+d ≤ check₂ a at last
  change d ≤ B at fail
  have cheap:=minima todo low
  have feasible : ¬(d < A ∨ 2*(A-1) < d ∨ p ≤ d ∨ 2*p-d-1 < (A-1)+d ∨ 2*p-d-1 < (n-1)+(A-1)) := by
    dsimp [n] at *; omega
  have chk : dimension n=true:=check
  simp only [dimension,List.all_eq_true,List.mem_range] at chk
  have Abranch:=chk A Ax
  rw [if_neg base.not_gt] at Abranch
  simp only [List.all_eq_true,List.mem_range] at Abranch
  have Dbranch:=Abranch d (by dsimp [p] at *; omega)
  change sector n A d=true at Dbranch
  unfold sector at Dbranch
  change (if _ then true else _) = true at Dbranch
  rw [if_neg feasible] at Dbranch
  have walkok : walk d A [A] A (2*p-d-1-(A-1)) (if A=2 then 1 else 0)
      (if A=3 then 1 else 0) todo.length=true := by simpa [len,p,n] using Dbranch
  have result:=walk_sound d A todo [A] A _ _ _ sorted low high (by omega) c2 c3 walkok
  rw [allxs]
  simpa only [todo,List.reverse_reverse] using result



end WCPStable

namespace WCPLiftCoverage

open WCPSquare WCPCyclicTable WCPShortLift

theorem shape_leaf {k : ℕ} (a : Fin ((k+1)+2) → ℕ) (length : 4 ≤ k+1)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a) (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a)
    (fail : check₁ a ≤ ∑ i,(info a i-1)) (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (check : dimension (k+1)=true) : leaf (List.ofFn (info a)) (check₁ a)=true := by
  exact WCPStable.shape a length lo mono last fail (wc 2 (by decide)) (WCPShortLift.caps a lo wc)
    (WCPStable.small_count a lo wc) check

end WCPLiftCoverage

open WCPSquare WCPCyclicTable WCPLiftCoverage

theorem op1056_penultimate_from_finite_code_certificates
    (bank_ok : ∀ c∈bank,valid c) (dimensions : ∀ n : Fin 63,4 ≤ n.val → dimension n.val=true)
    (n : ℕ) (hn : 4 ≤ n) (a : Fin (n+2) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : check₁ a ≤ ∑ i,(info a i-1)) (last : (∑ i,(info a i-1))+check₁ a ≤ check₂ a) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  intro wc
  obtain ⟨nlim,_,_,_⟩:=op1056_penultimate_counterexample_small_box n (by omega) a lo mono fail last wc
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact leaf_sound a lo mono last fail bank_ok
    (shape_leaf a (by omega) lo mono last fail wc (dimensions ⟨k+1,by omega⟩ (show 4 ≤ k+1 from hn))) wc
