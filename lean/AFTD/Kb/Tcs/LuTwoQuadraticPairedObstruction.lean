import AFTD.Prelude
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# lu_two_quadratic_paired_obstruction

Topic: graphs   Node: 17e79303add9

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Paired split tests at fixed field size. AFTD experiments 62975.

For q=5, n=9, K=−1, use the coefficient model of ordered pairs of distinct monic irreducible quadratics, each with two distinct local roots, choosing one root at each. Compute the Laurent coefficients by the two partial fractions. Among 120 choices, exactly 56 pass the first paired test, 48 the first two and 20 all three. Thus even the last step retains less than half in this family.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LUSplitQuad
abbrev V := ℕ × ℕ
abbrev Pair := V × V
def digits : List ℕ := [0,1,2,3,4]
def vectors : List V := digits.flatMap (fun a => digits.map (fun b => (a,b)))
def sub (x y : V) : V := ((x.1+5-y.1)%5,(x.2+5-y.2)%5)
def mul (p x y : V) : V :=
  ((x.1*y.1+100-p.2*x.2*y.2)%5, (x.1*y.2+y.1*x.2+100-p.1*x.2*y.2)%5)
def fourth (p : V) : V :=
  let a := mul p (0,1) (0,1)
  mul p a a
def opp (w : Pair) : Pair := (w.1,sub (fourth w.1) w.2)
def roots : List Pair :=
  vectors.flatMap fun p =>
    let b := (p.1*p.1+20-4*p.2)%5
    if b==2 || b==3 then
      (vectors.filter (fun y => y != sub (fourth p) y &&
        mul p (0,1) (mul p y (sub (fourth p) y)) == (4,0))).map fun y => (p,y)
    else []
def table : List Pair :=
  [((0,2),(1,4)),((0,2),(3,1)),((1,2),(3,1)),((1,2),(4,2)),
    ((2,4),(2,2)),((2,4),(3,1)),((3,4),(0,3)),((3,4),(0,4)),
    ((4,1),(1,4)),((4,1),(4,0)),((4,2),(3,2)),((4,2),(4,0))]
def moments (w : Pair) (q : V) : ℕ × ℕ × ℕ :=
  let b := w.1.1
  let c := w.1.2
  let u := (q.2+5-c)%5
  let v := (q.1+5-b)%5
  let z := ((u*u+c*v*v+100-b*u*v)%5)^3%5
  let s := mul w.1 w.2 (((u+20-b*v)*z)%5,((5-v)*z)%5)
  (s.2,(s.1+20-b*s.2)%5,((b*b+5-c)*s.2+20-b*s.1)%5)
def level (x y : Pair) : ℕ :=
  let s := moments x y.1
  let t := moments y x.1
  let a := (s.1+t.1)%5
  let b := (s.2.1+t.2.1)%5
  let c := (s.2.2+t.2.2)%5
  if a==0 then 0 else if b==0 then 1 else if a*c%5==b*b%5 then 2 else 3
def count (L : List Pair) (r : ℕ) : ℕ :=
  (L.map fun x => (L.filter (fun y => x.1 != y.1 &&
    decide (r ≤ level x y) && decide (r ≤ level (opp x) (opp y)))).length).sum
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8000 in
lemma ok : roots = table := by decide +kernel
end LUSplitQuad

open LUSplitQuad in
theorem lu_two_quadratic_paired_obstruction :
    count roots 0=120 ∧ count roots 1=56 ∧ count roots 2=48 ∧ count roots 3=20 ∧
    ¬ count roots 2 ≤ 2*count roots 3 := by
  rw [ok]
  decide +kernel
