import AFTD.Prelude

/-!
# lu_marked_terminal_recurrence_obstruction

Topic: graphs   Node: a12a8b61ac4a

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Obstruction to extending the large-prime majority test to the terminal coefficient step. Experiments 61069 and 61070.

In the explicit cubic coefficient recurrence LUCubic over residues modulo five, enumerate all monic cubics without complete splitting and all cubic Y with nonzero constant and leading coefficient. Exactly 56 pairs pass four steps and 24 pass five. Thus the recurrence need not retain half the marked pairs in each of the first five steps.
-/

namespace LUCubic

/-- For a root u of t³+a t²+b t+c test whether the residual quadratic
    has nonsquare discriminant. All coefficients are modulo five. -/
def goodAt (a b c u : ℕ) : Bool :=
  if (c+u*(b+u*(a+u)))%5 == 0 then
    let v := (a+u)%5
    let w := (b+u*v)%5
    let s := (v*v+25-4*w)%5
    s == 2 || s == 3
  else true

/-- A monic cubic with no split linear-quadratic presentation. -/
def marked (a b c : ℕ) : Bool :=
  goodAt a b c 0 && goodAt a b c 1 && goodAt a b c 2 && goodAt a b c 3 && goodAt a b c 4

/-- Cubic coefficient test for a run of r steps. Take D=t³+a t²+b t+c,
    Y=i+j t+k t²+l t³. Divide Y(t⁴−Y)+i² by l t D, determining the next
    cubic t³+x t²+y t+z by its high terms and testing all low terms.
    Update Y by reducing t⁴−Y modulo t times the next cubic. -/
def run : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_,_,_,_ => true
  | r+1,a,b,c,i,j,k,l =>
    if l == 0 then false else
    let u := l^3%5
    let x := ((k+25-l*l)*u+5-a)%5
    let y := ((j+50-2*l*k)*u+25-(b+a*x))%5
    let z := ((i+50-(2*l*j+k*k))*u+50-(c+b*x+a*y))%5
    (2*i*j+l*c*z)%5 == 0 && (2*i*k+j*j+l*(b*z+c*y))%5 == 0 &&
      (2*(i*l+j*k)+l*(a*z+b*y+c*x))%5 == 0 &&
      run r x y z (5-i) ((10-(j+z))%5) ((10-(k+y))%5) ((10-(l+x))%5)

def add5 (f : ℕ → ℕ) := f 0 + f 1 + f 2 + f 3 + f 4
def add4 (f : ℕ → ℕ) := f 1 + f 2 + f 3 + f 4

def block (r i l : ℕ) :=
  add5 fun a => add5 fun b => add5 fun c =>
    if marked a b c then
      add5 fun j => add5 fun k => if run r a b c i j k l then 1 else 0
    else 0

def total (r : ℕ) := add4 fun i => add4 fun l => block r i l

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice11 : block 4 1 1 = 4 ∧ block 5 1 1 = 3 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice12 : block 4 1 2 = 4 ∧ block 5 1 2 = 3 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice13 : block 4 1 3 = 4 ∧ block 5 1 3 = 3 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice14 : block 4 1 4 = 4 ∧ block 5 1 4 = 3 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice21 : block 4 2 1 = 3 ∧ block 5 2 1 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice22 : block 4 2 2 = 3 ∧ block 5 2 2 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice23 : block 4 2 3 = 3 ∧ block 5 2 3 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice24 : block 4 2 4 = 3 ∧ block 5 2 4 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice31 : block 4 3 1 = 3 ∧ block 5 3 1 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice32 : block 4 3 2 = 3 ∧ block 5 3 2 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice33 : block 4 3 3 = 3 ∧ block 5 3 3 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice34 : block 4 3 4 = 3 ∧ block 5 3 4 = 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice41 : block 4 4 1 = 4 ∧ block 5 4 1 = 3 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice42 : block 4 4 2 = 4 ∧ block 5 4 2 = 3 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice43 : block 4 4 3 = 4 ∧ block 5 4 3 = 3 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma slice44 : block 4 4 4 = 4 ∧ block 5 4 4 = 3 := by decide +kernel

end LUCubic

open LUCubic in
theorem lu_marked_terminal_recurrence_obstruction :
    total 4 = 56 ∧ total 5 = 24 ∧ ¬ (∀ r : ℕ, r < 5 → total r ≤ 2*total (r+1)) := by
  have a : total 4 = 56 := by
    simp only [total,add4,slice11.1,slice12.1,slice13.1,slice14.1,slice21.1,slice22.1,slice23.1,slice24.1,slice31.1,slice32.1,slice33.1,slice34.1,slice41.1,slice42.1,slice43.1,slice44.1] <;> norm_num
  have b : total 5 = 24 := by
    simp only [total,add4,slice11.2,slice12.2,slice13.2,slice14.2,slice21.2,slice22.2,slice23.2,slice24.2,slice31.2,slice32.2,slice33.2,slice34.2,slice41.2,slice42.2,slice43.2,slice44.2] <;> norm_num
  refine ⟨a,b,fun h => ?_⟩
  have h' : total 4 ≤ 2*total 5 := h 4 (by decide)
  omega
