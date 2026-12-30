import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOmissionObstruction

/-!
# matching_retention_transfer_obstruction

Topic: combinatorics   Node: b09e34a7220d

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Whole-edge transfer test, experiments 92435, 92505 and 92509.

For an explicit cross-saturated triple X,X,Y on six bits with X contained in Y and a nonempty double packing, every deletion passes the normalized count comparison. Nevertheless two prescribed left masks have only one possible right mask between them when the removed part must contain a whole low win.
-/

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
namespace Retain.Transfer
open Retain.Omissions
def X : ℕ := 18446454837710090368
def Y : ℕ := 18446744043644778744
def splice (v b x : ℕ) : ℕ := x % (1 <<< v) + ((2 * (x >>> v) + b) <<< v)
def sectionAt (n p v b : ℕ) : ℕ :=
  (List.range (1 <<< (n-1))).foldl (fun t i =>
    if p.testBit (splice v b i) then t ||| (1 <<< i) else t) 0
def pairAt (v : ℕ) : ℕ × ℕ :=
  if v ≤ 1 then (14,26) else if v ≤ 3 then (13,14) else if v = 4 then (13,21) else (21,22)
def missing (v : ℕ) : Bool :=
  let a := sectionAt 6 X v 0
  let b := sectionAt 6 X v 1
  let l := pair 5 a b &&& (full 5 ^^^ pair 5 a a)
  let r := b &&& (full 5 ^^^ fill 5 a (fill 5 a a))
  let (u,w) := pairAt v
  let reaches := fun x y : ℕ => x &&& y == x && a.testBit (x ^^^ y)
  let targets := (List.range 32).filter fun x =>
    r.testBit x && (reaches x u || reaches x w)
  u != w && l.testBit u && l.testBit w && decide (pop 5 l ≤ pop 5 r) && targets.length == 1
end Retain.Transfer

open Retain.Omissions Retain.Transfer in
/-- For an explicit cross-saturated triple X,X,Y on six bits with X contained in Y and a nonempty double packing, every deletion passes the normalized count comparison. Nevertheless two prescribed left masks have only one possible right mask between them when the removed part must contain a whole low win. -/
theorem matching_retention_transfer_obstruction :
    valid 6 X X Y ∧ X &&& Y = X ∧ pair 6 X X ≠ 0 ∧
      ∀ i : Fin 6, missing i.val = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
