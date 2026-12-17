import AFTD.Prelude

/-!
# lu_sparse_power_lift_obstruction

Topic: graphs   Node: b34f6ebf0ecc

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Matching coefficients and weighted Jacobi transfers. Experiments 65038, 65064, 65066, 65067.

In the explicit residue-list recursion over F5 for monomial denominators, start at [1]. Grow a length l list v by prefixing a nonzero coefficient and l−1 zeros, or by prefixing two nonzero coefficients and l−1 zeros. Keep those passing straight, the test of successive leading coefficients by denominator-free Euclidean division in the parity-compressed representation of X^(2d−1) and v(X²) at the new length d. At lengths 3,6,13,27 the surviving counts are 12,48,36,0. This rules out that sparse recursion as a universal construction for the local histories.
-/

set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 3200000
namespace LUSparse

def straight : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | i+1, a, b =>
    let x := a.getLast?.getD 0
    let y := b.getLast?.getD 0
    y != 0 &&
      straight i b ((List.zipWith (fun u v => (y*u+4*x*v)%5)
        a (if i%2=0 then b else 0::b)).dropLast)

def pass (v : List ℕ) : Bool :=
  straight (2*v.length-1) (List.replicate (v.length-1) 0 ++ [1]) v

def slots : List ℕ := [1,2,3,4]

def grow (extra : Bool) (v : List ℕ) : List (List ℕ) :=
  let t := List.replicate (v.length-1) 0 ++ v
  let all := if extra then slots.flatMap (fun x => slots.map (fun y => x::y::t))
    else slots.map (fun x => x::t)
  all.filter pass


def stage6 := (grow true [1]).flatMap (grow false)
def stage13 := stage6.flatMap (grow true)

lemma l3 : (grow true [1]).length=12 := by decide +kernel
lemma l6 : stage6.length=48 := by decide +kernel
lemma computed : stage13 = [[1, 2, 0, 0, 0, 0, 0, 3, 0, 0, 1, 2, 1], [1, 3, 0, 0, 0, 0, 0, 2, 0, 0, 1, 3, 1], [2, 3, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1], [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1], [4, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1], [1, 3, 0, 0, 0, 0, 0, 2, 0, 0, 2, 1, 1], [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 1, 1], [1, 2, 0, 0, 0, 0, 0, 3, 0, 0, 2, 1, 1], [4, 3, 0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 1], [3, 1, 0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 1], [3, 4, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 1], [4, 2, 0, 0, 0, 0, 0, 4, 0, 0, 2, 3, 1], [1, 3, 0, 0, 0, 0, 0, 2, 0, 0, 2, 4, 1], [1, 2, 0, 0, 0, 0, 0, 3, 0, 0, 2, 4, 1], [3, 3, 0, 0, 0, 0, 0, 3, 0, 0, 2, 4, 1], [2, 2, 0, 0, 0, 0, 0, 4, 0, 0, 2, 4, 1], [3, 4, 0, 0, 0, 0, 0, 4, 0, 0, 2, 4, 1], [4, 3, 0, 0, 0, 0, 0, 4, 0, 0, 2, 4, 1], [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 1], [4, 1, 0, 0, 0, 0, 0, 3, 0, 0, 3, 1, 1], [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 1], [2, 4, 0, 0, 0, 0, 0, 2, 0, 0, 3, 2, 1], [3, 3, 0, 0, 0, 0, 0, 2, 0, 0, 3, 2, 1], [4, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 2, 1], [1, 4, 0, 0, 0, 0, 0, 4, 0, 0, 3, 2, 1], [3, 1, 0, 0, 0, 0, 0, 4, 0, 0, 3, 2, 1], [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 3, 1], [3, 4, 0, 0, 0, 0, 0, 1, 0, 0, 3, 3, 1], [2, 1, 0, 0, 0, 0, 0, 3, 0, 0, 3, 3, 1], [3, 2, 0, 0, 0, 0, 0, 3, 0, 0, 3, 3, 1], [4, 4, 0, 0, 0, 0, 0, 3, 0, 0, 3, 3, 1], [1, 4, 0, 0, 0, 0, 0, 4, 0, 0, 3, 3, 1], [4, 4, 0, 0, 0, 0, 0, 2, 0, 0, 3, 4, 1], [3, 3, 0, 0, 0, 0, 0, 3, 0, 0, 3, 4, 1], [1, 4, 0, 0, 0, 0, 0, 4, 0, 0, 4, 1, 1], [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 4, 1]] := by decide +kernel

lemma leaf0 : grow true [1, 2, 0, 0, 0, 0, 0, 3, 0, 0, 1, 2, 1] = [] := by decide +kernel
lemma leaf1 : grow true [1, 3, 0, 0, 0, 0, 0, 2, 0, 0, 1, 3, 1] = [] := by decide +kernel
lemma leaf2 : grow true [2, 3, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1] = [] := by decide +kernel
lemma leaf3 : grow true [3, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1] = [] := by decide +kernel
lemma leaf4 : grow true [4, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1] = [] := by decide +kernel
lemma leaf5 : grow true [1, 3, 0, 0, 0, 0, 0, 2, 0, 0, 2, 1, 1] = [] := by decide +kernel
lemma leaf6 : grow true [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 1, 1] = [] := by decide +kernel
lemma leaf7 : grow true [1, 2, 0, 0, 0, 0, 0, 3, 0, 0, 2, 1, 1] = [] := by decide +kernel
lemma leaf8 : grow true [4, 3, 0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 1] = [] := by decide +kernel
lemma leaf9 : grow true [3, 1, 0, 0, 0, 0, 0, 4, 0, 0, 2, 2, 1] = [] := by decide +kernel
lemma leaf10 : grow true [3, 4, 0, 0, 0, 0, 0, 1, 0, 0, 2, 3, 1] = [] := by decide +kernel
lemma leaf11 : grow true [4, 2, 0, 0, 0, 0, 0, 4, 0, 0, 2, 3, 1] = [] := by decide +kernel
lemma leaf12 : grow true [1, 3, 0, 0, 0, 0, 0, 2, 0, 0, 2, 4, 1] = [] := by decide +kernel
lemma leaf13 : grow true [1, 2, 0, 0, 0, 0, 0, 3, 0, 0, 2, 4, 1] = [] := by decide +kernel
lemma leaf14 : grow true [3, 3, 0, 0, 0, 0, 0, 3, 0, 0, 2, 4, 1] = [] := by decide +kernel
lemma leaf15 : grow true [2, 2, 0, 0, 0, 0, 0, 4, 0, 0, 2, 4, 1] = [] := by decide +kernel
lemma leaf16 : grow true [3, 4, 0, 0, 0, 0, 0, 4, 0, 0, 2, 4, 1] = [] := by decide +kernel
lemma leaf17 : grow true [4, 3, 0, 0, 0, 0, 0, 4, 0, 0, 2, 4, 1] = [] := by decide +kernel
lemma leaf18 : grow true [3, 2, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 1] = [] := by decide +kernel
lemma leaf19 : grow true [4, 1, 0, 0, 0, 0, 0, 3, 0, 0, 3, 1, 1] = [] := by decide +kernel
lemma leaf20 : grow true [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 1] = [] := by decide +kernel
lemma leaf21 : grow true [2, 4, 0, 0, 0, 0, 0, 2, 0, 0, 3, 2, 1] = [] := by decide +kernel
lemma leaf22 : grow true [3, 3, 0, 0, 0, 0, 0, 2, 0, 0, 3, 2, 1] = [] := by decide +kernel
lemma leaf23 : grow true [4, 1, 0, 0, 0, 0, 0, 2, 0, 0, 3, 2, 1] = [] := by decide +kernel
lemma leaf24 : grow true [1, 4, 0, 0, 0, 0, 0, 4, 0, 0, 3, 2, 1] = [] := by decide +kernel
lemma leaf25 : grow true [3, 1, 0, 0, 0, 0, 0, 4, 0, 0, 3, 2, 1] = [] := by decide +kernel
lemma leaf26 : grow true [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 3, 3, 1] = [] := by decide +kernel
lemma leaf27 : grow true [3, 4, 0, 0, 0, 0, 0, 1, 0, 0, 3, 3, 1] = [] := by decide +kernel
lemma leaf28 : grow true [2, 1, 0, 0, 0, 0, 0, 3, 0, 0, 3, 3, 1] = [] := by decide +kernel
lemma leaf29 : grow true [3, 2, 0, 0, 0, 0, 0, 3, 0, 0, 3, 3, 1] = [] := by decide +kernel
lemma leaf30 : grow true [4, 4, 0, 0, 0, 0, 0, 3, 0, 0, 3, 3, 1] = [] := by decide +kernel
lemma leaf31 : grow true [1, 4, 0, 0, 0, 0, 0, 4, 0, 0, 3, 3, 1] = [] := by decide +kernel
lemma leaf32 : grow true [4, 4, 0, 0, 0, 0, 0, 2, 0, 0, 3, 4, 1] = [] := by decide +kernel
lemma leaf33 : grow true [3, 3, 0, 0, 0, 0, 0, 3, 0, 0, 3, 4, 1] = [] := by decide +kernel
lemma leaf34 : grow true [1, 4, 0, 0, 0, 0, 0, 4, 0, 0, 4, 1, 1] = [] := by decide +kernel
lemma leaf35 : grow true [1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 4, 4, 1] = [] := by decide +kernel

end LUSparse

open LUSparse in
theorem lu_sparse_power_lift_obstruction :
    let a := grow true [1]
    let b := a.flatMap (grow false)
    let c := b.flatMap (grow true)
    let d := c.flatMap (grow true)
    (a.length,b.length,c.length,d.length) = (12,48,36,0) := by
  change ((grow true [1]).length,stage6.length,stage13.length,(stage13.flatMap (grow true)).length)=_
  rw [l3,l6,computed]
  simp only [List.flatMap_cons,List.flatMap_nil,List.nil_append,
    leaf0,leaf1,leaf2,leaf3,leaf4,leaf5,
    leaf6,leaf7,leaf8,leaf9,leaf10,leaf11,
    leaf12,leaf13,leaf14,leaf15,leaf16,leaf17,
    leaf18,leaf19,leaf20,leaf21,leaf22,leaf23,
    leaf24,leaf25,leaf26,leaf27,leaf28,leaf29,
    leaf30,leaf31,leaf32,leaf33,leaf34,leaf35]
  rfl
