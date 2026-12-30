import AFTD.Prelude

/-!
# matching_retention_all_halvings_fail

Topic: combinatorics   Node: 406eb8cac146

Provenance: original. Related work: IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. AFTD's normalized power deletion question from IN-3377, a proposed strengthening of the induction toward the open problem. The paper does not posit this rule. Experiments 92677, 92679, 92682 and 92683, campaign note six-pairs.md.

On six pairs of sites and a center, a win needs five occupied pairs or two full pairs and a third occupied pair, or with the center just three occupied pairs or two full pairs. Use mask truth tables with bit zero for the empty set. Let tops be disjoint double wins, take dual by reflecting and complementing, and form the gap by counting wins that do not contain a win disjoint from a dual top witness, then subtracting twice the top count. There is no empty win or triple win. The dual of disjoint occurrence of wins and the dual of tops equals the wins. There are 858 tops and gap 3650. On deleting any site and recomputing the dual on the remaining ground there are 79 tops and gap 1870 for the center, or 239 tops and gap 1835 otherwise. Every deletion therefore leaves strictly more than half the gap.
-/

set_option maxRecDepth 5500
set_option maxHeartbeats 2500000
namespace Retain.SixPairs

/-- Bit X of a truth table records membership of the mask X. -/
def cubeBits : ℕ := (1 <<< 8192) - 1
def stripe (i : ℕ) : ℕ := cubeBits / ((1 <<< (1 <<< i)) + 1)
def takeBit (i t : ℕ) : ℕ := (t &&& stripe i) <<< (1 <<< i)
def mirror (x : ℕ) : ℕ :=
  (List.range 13).foldl (fun a i =>
    takeBit i a ||| ((a >>> (1 <<< i)) &&& stripe i)) x
def pop (x : ℕ) : ℕ :=
  (List.range 13).foldl (fun a i =>
    (a &&& stripe i) + ((a >>> (1 <<< i)) &&& stripe i)) x

/-- Adjoin a disjoint witness with s singleton pairs and b full pairs.
The last pair supplies no new bit, just one bit or both bits. -/
def place : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, s, b, x => if s + b = 0 then x else 0
  | m+1, s, b, x =>
    let i := 2*m
    let one := if s = 0 then 0 else
      let y := place m (s-1) b x
      takeBit i y ||| takeBit (i+1) y
    let two := if b = 0 then 0 else
      takeBit i (takeBit (i+1) (place m s (b-1) x))
    place m s b x ||| one ||| two

def adjoinWin (x : ℕ) : ℕ :=
  place 6 5 0 x ||| place 6 1 2 x |||
    takeBit 12 (place 6 3 0 x ||| place 6 0 2 x)
def wins : ℕ := adjoinWin cubeBits
def tops : ℕ := adjoinWin wins

/-- Parameter d is zero on the full ground and a one-bit mask on a deletion. -/
def ground (d : ℕ) : ℕ := if d = 0 then cubeBits else cubeBits / ((1 <<< d) + 1)
def dual (d x : ℕ) : ℕ :=
  ground d ^^^ (mirror (x &&& ground d) >>> d)
def followed (d : ℕ) : ℕ := ground d &&& adjoinWin (dual d tops)
def regular (d : ℕ) : ℕ := pop (ground d &&& wins &&& (cubeBits ^^^ followed d))
def topCount (d : ℕ) : ℕ := pop (ground d &&& tops)
def eta (d : ℕ) : ℤ := (regular d : ℤ) - 2 * topCount d

end Retain.SixPairs

open Retain.SixPairs in
/-- On six pairs of sites and a center, a win needs five occupied pairs or two full pairs and a third occupied pair, or with the center just three occupied pairs or two full pairs. Use mask truth tables with bit zero for the empty set. Let tops be disjoint double wins, take dual by reflecting and complementing, and form the gap by counting wins that do not contain a win disjoint from a dual top witness, then subtracting twice the top count. There is no empty win or triple win. The dual of disjoint occurrence of wins and the dual of tops equals the wins. There are 858 tops and gap 3650. On deleting any site and recomputing the dual on the remaining ground there are 79 tops and gap 1870 for the center, or 239 tops and gap 1835 otherwise. Every deletion therefore leaves strictly more than half the gap. -/
theorem matching_retention_all_halvings_fail :
    wins.testBit 0 = false ∧ adjoinWin tops = 0 ∧
    dual 0 (followed 0) = wins ∧ topCount 0 = 858 ∧ eta 0 = 3650 ∧
    (∀ i : Fin 13, let d := 1 <<< i.val
      topCount d = (if i.val = 12 then 79 else 239) ∧
      eta d = (if i.val = 12 then 1870 else 1835)) ∧
    ∀ i : Fin 13, eta 0 < 2 * eta (1 <<< i.val) := by
  have full : eta 0 = 3650 := by decide +kernel
  have data : ∀ i : Fin 13, let d := 1 <<< i.val
      topCount d = (if i.val = 12 then 79 else 239) ∧
      eta d = (if i.val = 12 then 1870 else 1835) := by
    decide +kernel
  refine ⟨?_,?_,?_,?_,full,data,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  intro i
  rw [full,(data i).2]
  split <;> decide
