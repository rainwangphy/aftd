import AFTD.Prelude
import AFTD.Kb.Tcs.LuMarkedTerminalRecurrenceObstruction

/-!
# lu_paired_marked_cubic_obstruction

Topic: graphs   Node: 51317e12e0a1

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Refutes paired half retention for a large prime factor in the explicit coefficient model. This does not refute it for prime denominators.

In the cubic coefficient model over residues modulo five at n=8 and K=−1 there are 84 marked starts and only 40 survive both first tests. Thus even the first paired step need not retain half of the marked set. Here D=t³+a t²+b t+c has LUCubic.marked true, Y=i+j t+k t²+l t³ has i=1 or 4 and tD divides Y(t⁴−Y)+1. The two leading coefficients tested are l and −a−l.
-/

namespace LUPairedCubic
open LUCubic

def valid (a b c i j k l : ℕ) : Bool :=
  let u := (k+50-(l*l+a*l))%5
  let v := (j+75-(2*k*l+a*u+b*l))%5
  let w := (i+100-(2*j*l+k*k+a*v+b*u+c*l))%5
  (2*i*j+c*w)%5 == 0 && (2*i*k+j*j+c*v+b*w)%5 == 0 &&
    (2*(i*l+j*k)+a*w+b*v+c*u)%5 == 0

def count (both : Bool) (i l : ℕ) :=
  add5 fun a => add5 fun b => add5 fun c =>
    if marked a b c && (!both || (l != 0 && (l+a)%5 != 0)) then
      add5 fun j => add5 fun k => if valid a b c i j k l then 1 else 0
    else 0

def size (both : Bool) := add5 (count both 1) + add5 (count both 4)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma row10 : count false 1 0 = 14 ∧ count true 1 0 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma row11 : count false 1 1 = 7 ∧ count true 1 1 = 5 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma row12 : count false 1 2 = 7 ∧ count true 1 2 = 5 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma row13 : count false 1 3 = 7 ∧ count true 1 3 = 5 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma row14 : count false 1 4 = 7 ∧ count true 1 4 = 5 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma row40 : count false 4 0 = 14 ∧ count true 4 0 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma row41 : count false 4 1 = 7 ∧ count true 4 1 = 5 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma row42 : count false 4 2 = 7 ∧ count true 4 2 = 5 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma row43 : count false 4 3 = 7 ∧ count true 4 3 = 5 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma row44 : count false 4 4 = 7 ∧ count true 4 4 = 5 := by decide +kernel

end LUPairedCubic

open LUPairedCubic LUCubic in
theorem lu_paired_marked_cubic_obstruction :
    LUPairedCubic.size false=84 ∧ LUPairedCubic.size true=40 ∧
      ¬ LUPairedCubic.size false ≤ 2*LUPairedCubic.size true := by
  simp only [LUPairedCubic.size,add5,row10.1,row10.2,row11.1,row11.2,row12.1,row12.2,row13.1,row13.2,row14.1,row14.2,row40.1,row40.2,row41.1,row41.2,row42.1,row42.2,row43.1,row43.2,row44.1,row44.2] <;> norm_num
