import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockOrderedAtoms
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuarticPrice
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockResidueSign
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFivePrice
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockLateRulesOfSigns
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentVertices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuinticFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentChord
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementContinuous
import AFTD.Kb.Tcs.G

/-!
# condorcet_clock_quartic_atom_cover

Topic: social_choice   Node: 6d104dccb731

Provenance: helper lemma. OP-4157, IN-2762. Private comparison with one shared clock. See state/campaigns/condorcet_four_tools/twenty.md and tangent/layout.md. Exact comparison experiments 78866, 78936, 79121, 79173, 79188 and 79270.

On a time rectangle with both endpoint tests satisfied, the adjusted linear price and three convex quartic offers dominate the ordered kernel for every retirement atom.
-/

section
namespace ClockGrid
open LateSign ClockFive ClockExit
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

structure Cut where
  atTick : ℤ
  ht : Fin 4 → Fin 3 → ℤ

structure Sheet where
  t : Tile
  theta : ℤ
  tangent : ℤ
  cuts : List Cut
  speeds : List ℤ
  compact : Bool

section polynomials
variable {α : Type} [Add α] [Sub α] [Mul α] [Cst α]

def interp (u a b : α) := a+(b-a)*u
def height (a b c v : α) := interp v (interp v a b) (interp v b c)
def gapAt (s : Cut) (u v : α) :=
  let h := fun i j => (cst (s.ht i j) 9999999999 : α)
  let g := fun i => height (h i 0) (h i 1) (h i 2) v
  interp u (height (g 0) (g 1) (g 2) u) (height (g 1) (g 2) (g 3) u)

def qAt (m : Tile) (u : α) := interp u (cst m.l 999) (cst m.r 999)
def dAt (m : Tile) (v : α) := interp v (loc m false) (loc m true)
def gammaAt (m : Tile) (u : α) := interp u (cst (m.g false) 99999999999) (cst (m.g true) 99999999999)
def angle (m : Sheet) : α := cst m.tangent 99999999999
def part (m : Sheet) : α := cst m.theta 99999999999
def mark (s : Cut) : α := cst s.atTick 99999999999

def H : α := cst 21 49
def L : α := cst 29 49
def nF (q : α) := H*(one-q)
def hF (q : α) := cst 269 499+cst 461 999*q
def liveF (q : α) := q*hF q
def kF (q : α) := nF q+liveF q
def extraF (q : α) := one+q*ggF one q
def lowF (q : α) := kF q*extraF q
def bF (q : α) := (one-q)*hF (q+q*(one-(one-q)*ggF one q))
def denomF (q t : α) := liveF q+(one-cst 1 1*t)*bF q
def joinF (q t : α) := kF q*denomF q t + cst 1 1*t*(one-kF q)*liveF q
def jointV (q t : α) := joinF q t-bF q*(cst 1 1*t*(one-kF q))-cst 1 1*t*(one-kF q)*liveF q
def maxF (q : α) := kF q*(hF q-bF q*ggF one q)
def act (m : Tile) (q d : α) :=
  match m.band with
  | 0 => interp d (lowF q) (kF q)
  | 1 => interp (d-one) (kF q) H
  | _ => H*(cst 3 0-d)
def lowY (q d : α) := one-nF q*interp d (extraF q) one
def cap0 (Y : α) := capF one (one-Y)
def accel0 (Y : α) := cst 146 99*cst 50 20-cst 922 999*(cst 50 20*cst 50 20)*(one-Y)
def coeff0 (Y : α) := cst 1 1*(accel0 Y*cst 1000001 999999-one)
def scaledArc (D j Y : α) := (D-coeff0 Y*j)*(D+cst 1 1*j)+cst 533 9999*(j*j)
def arcCheck (m : Tile) (s : Cut) (u v : α) (i : ℕ) :=
  let q := qAt m u
  let d := dAt m v
  let z := mark s
  let n := nF q
  let D := liveF q
  let Y := lowY q d
  let j := (one-z)*n
  let W := scaledArc D j Y
  match i with
  | 0 => cst 4 0*D-j
  | 1 => cst 1 1*D-coeff0 Y*j
  | _ => n*W*((one-z)*act m q d-gapAt s u v) -
      kF q*(cst 1000001 999999*cap0 Y*j*(D+cst 1 1*j)+cst 1 999999999999*W)

def mesh (m : Sheet) (j : ℕ) : Cut :=
  (m.cuts.getD (j-1) ⟨100000000000,fun _ _ => 0⟩)
def xi (m : Sheet) (j : ℕ) : α :=
  match j with
  | 0 => cst 0 0
  | i+1 => mark (mesh m (i+1))
def eta (m : Sheet) (u v : α) (j : ℕ) : α :=
  match j with
  | 0 => cst 0 0
  | i+1 => gapAt (mesh m (i+1)) u v

def dform (a b c v : α) :=
  cst 2 0*a*v+cst 3 0*b*pw v 2+cst 4 0*c*pw v 3
def pieceF (a b c l r x y : α) :=
  let h := a*(l+r)+b*(l*l+l*r+r*r)+c*(pw l 3+l*l*r+l*r*r+pw r 3)
  (h-dform a b c l)*x+(dform a b c r-h)*y
def accum (f : ℕ → α) : ℕ → α
  | 0 => cst 0 0
  | j+1 => accum f j+f j
def amount (m : Sheet) (u v a b c : α) :=
  let f := act m.t (qAt m.t u) (dAt m.t v)
  let z := fun i => (xi m i:α)
  let y := fun i => (z i*f + eta m u v i)
  f*dform a b c one - accum (fun i => pieceF a b c (z i) (z (i+1)) (y i) (y (i+1))) (m.cuts.length+1)

def bend0 (a : ℕ → α) := a 2
def bend1 (a : ℕ → α) := a 2+cst 3 1*a 3
def bend2 (a : ℕ → α) := a 2+cst 3 0*a 3+cst 6 0*a 4
def linF (a : ℕ → α) := a 1-a 2-a 3-a 4
def totalF (m : Sheet) (u v : α) (a : ℕ → α) :=
  a 0+act m.t (qAt m.t u) (dAt m.t v)*linF a+
    amount m u v one (cst (-2) 2) (cst 1 5)*bend0 a+
    amount m u v (cst 0 0) (cst 2 2) (cst (-1) 2)*bend1 a+
    amount m u v (cst 0 0) (cst 0 0) (cst 1 5)*bend2 a

def rowsF (m : Tile) (u v : α) (a b c : Fin 5 → α) (j : ℕ) :=
  let h := fun s f => comb one 0 a b c (scalars (m.tab s f j)) (indices j)
  interp v (interp u (h false false) (h false true)) (interp u (h true false) (h true true))
end polynomials
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockFive ClockExit
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Cst α]

def axis (q t : α) := denomF q t*hF q
def zeroF : α := cst 0 0
def halfF : α := cst 1 1
def obsF (a b c d : α) : Fin 5 → α := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => zeroF

def planeF (t M A V : α) := t*t*M+(one-cst 2 0*t)*A-(one-t)*(one-t)*V

/-- Eight moment vectors times the common denominator E h. -/
def basisF (q t : α) (i : Fin 8) : Fin 5 → α :=
  let M := axis q t
  let u := joinF q t*hF q
  let v := jointV q t*hF q
  let f := lowF q*M
  let l := maxF q*denomF q t
  match i.val with
  | 0 => obsF M zeroF zeroF zeroF
  | 1 => obsF M (kF q*M) (kF q*M) zeroF
  | 2 => obsF M (halfF*t*M) zeroF (halfF*t*M)
  | 3 => obsF M u v (u-v)
  | 4 => obsF M f zeroF zeroF
  | 5 => obsF M f l zeroF
  | 6 => obsF M f zeroF (planeF t M f zeroF)
  | _ => obsF M f l (planeF t M f l)

def globalF (q t : α) := kF q*axis q t
def alive (q t : α) (i : Fin 8) := globalF q t-nF q*basisF q t i 1
def inert (q t : α) (i : Fin 8) := alive q t i-liveF q*basisF q t i 2
def bandY (m : Tile) (q d : α) := kF q-nF q*act m q d
def readF (m : Tile) (q d : α) :=
  match m.band with
  | 0 => kF q*cap0 (lowY q d)
  | _ => liveF q*act m q d

def target (m : Sheet) (u v : α) (a b c : Fin 5 → α) :=
  totalF m u v (rowsF m.t u v a b c)

def curveF (m : Sheet) (u v : α) (i j l : Fin 8) (p : ℕ) :=
  let r := basisF (qAt m.t u) (angle m)
  let a := rowsF m.t u v (r i) (r j) (r l)
  match p with
  | 0 => bend0 a
  | 1 => bend1 a
  | _ => bend2 a

def diff (n : ℕ) : Fin 5 → α :=
  match n with
  | 0 => obsF zeroF zeroF one zeroF
  | 1 => obsF zeroF zeroF one (zeroF-one)
  | _ => obsF zeroF zeroF zeroF one

/-- Slope of the integrated common price, with the lower bound for the V direction. -/
def slopeF (m : Sheet) (u v : α) (i j : Fin 8) (p : ℕ) :=
  let q := qAt m.t u
  let d := dAt m.t v
  let t := angle m
  let k := kF q
  let r := basisF q t
  let h := target m u v (diff p) (r i) (r j)
  let y := bandY m.t q d
  let b := inert q t
  if p = 2 then h else
    pw k 4*h + (cst 56 99*y-cst 60 99*readF m.t q d)*liveF q*b i*b j

def quarter (Y C : α) :=
  let c := cap0 Y
  let w := C-Y+c
  let b := halfF*(w+(accel0 Y-one)*c)
  cst 3 159*w-cst 11 3839*b

def correction (m : Sheet) (q d R x y z : α) (floor : Bool) :=
  if m.theta = 0 then zeroF else
    let Y := lowY q d
    let C := if floor then L else Y-cap0 Y
    let r := R*L
    part m*kF q*quarter Y C*(L*L)*pw R 6*((x-r)+(y-r)+(z-r))

def lossF (R Y x y z : α) :=
  Y*(x*y*z)*pw R 3-(delF false+cst 21 999999999)*pw R 7-scoreF false R Y x y z

def velocity (w : α) := KF one w*capF one w
def gain (w g : α) := velocity w+JF one w*w*(one-g)
def mixT (w P Q T : α) :=
  cst 28 24*(cst 4 4*(T-Q)-cst 4 24*(P-Q))-(cst 4 4+cst 13 9*w)*Q

/-- Endpoint 0 is Y, endpoint 1 is L and endpoint 2 is the minimum inactive mass. -/
def edgeF (m : Sheet) (u v w : α) (i j l : Fin 8) (e : ℕ) :=
  let q := qAt m.t u
  let d := dAt m.t v
  let t := angle m
  let k := kF q
  let M := axis q t
  let R := globalF q t
  let Y := bandY m.t q d
  let r := basisF q t
  let x := alive q t i
  let y := alive q t j
  let z := alive q t l
  let a := inert q t i
  let b := inert q t j
  let c := inert q t l
  let P := x*y*z
  let Q := a*b*c
  let T := jointF one x y z a b c
  let g := gammaAt m.t u
  let br := m.t.br
  let paid := pw k 9*pw M 4*target m u v (r i) (r j) (r l)
  let B := match e with
    | 0 => zeroF
    | 1 => Y-k*L
    | _ => readF m.t q d
  let s := k*scoreF br R (M*Y) x y z+correction m q d R x y z (decide (e ≤ 1))
  let S := if e = 0 then
      s+(one-part m)*(k*lossF R (M*Y) x y z-Y*cst 50 28*lossF R (R*L) x y z)
    else s
  gain w g*(Y*S) + gapF br one w *
    (k*pw R 4*(B*mixT w P Q T-Y*KF one w*(P-Q)) - JF one w*paid)

def endF (m : Sheet) (u v w : α) (i j l : Fin 8) (e : ℕ) :=
  if m.t.band = 2 ∧ e ≠ 0 then
    let q := qAt m.t u
    let d := dAt m.t v
    let b := readF m.t q d
    b*edgeF m u v w i j l 1+(bandY m.t q d-b-kF q*L)*edgeF m u v w i j l 0
  else edgeF m u v w i j l e
end
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockEcho ClockTangent ClockFive ClockExit
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

lemma one_eq : (one : ℝ) = 1 := by norm_num [one,cst]
lemma zero_eq : (zeroF : ℝ) = 0 := by norm_num [zeroF,cst]
lemma half_eq : (halfF : ℝ) = 1/2 := by norm_num [halfF,cst]
lemma low_eq : (L : ℝ) = ClockMean.L := by norm_num [L,cst,ClockMean.L]
lemma kF_eq (q : ℝ) : kF q = dg q := by
  simp only [kF,nF,H,liveF,hF,one_eq,dg,cst]; push_cast; ring
lemma liveF_eq (q : ℝ) : liveF q = bar q := by
  simp only [liveF,hF,bar,cst]; push_cast; ring
lemma nF_eq (q : ℝ) : nF q = 21/50*(1-q) := by
  simp only [nF,H,one_eq,cst]; norm_num
lemma hF_eq (q : ℝ) : hF q = 269/500+461/1000*q := by
  simp only [hF,cst]; norm_num
lemma gF_eq (q : ℝ) : ggF one q = ClockGuard.g q := by
  simp only [ggF,one_eq,pw_real,ClockGuard.g,cst]; push_cast; ring
lemma lowF_eq (q : ℝ) : lowF q = frontier q := by
  rw [lowF,kF_eq,extraF,gF_eq,one_eq,ClockTangent.frontier]
lemma bF_eq (q : ℝ) : bF q = (1-q)*(269/500+461/1000*(q+ClockGuard.lift q)) := by
  rw [bF,hF_eq,gF_eq,one_eq,ClockGuard.lift]

variable {q t : ℝ}
lemma lowY_eq (ql : 1/5 ≤ q) (qh : q < 1) (m : Tile) (hb : m.band = 0) (d : ℝ) :
    lowY q d = 1-elapsed q*act m q d := by
  obtain ⟨_,_,_,_,e,_⟩ := ClockFive.limits (show 0 < q by linarith) qh
  simp only [lowY,nF_eq,act,hb,lowF,kF_eq,interp,one_eq,← e]
  ring

lemma bandY_eq (ql : 1/5 ≤ q) (qh : q < 1) (m : Tile) (d : ℝ) :
    bandY m q d = kF q*(1-elapsed q*act m q d) := by
  obtain ⟨_,_,_,_,e,_⟩ := ClockFive.limits (show 0 < q by linarith) qh
  rw [bandY,nF_eq,kF_eq,← e]; ring

lemma hpos (ql : 1/5 ≤ q) : 0 < hF q := by rw [hF_eq]; linarith
lemma live_pos (ql : 1/5 ≤ q) : 0 < liveF q := by
  exact mul_pos (by linarith) (hpos ql)

lemma tilt_eq (ql : 1/5 ≤ q) (qh : q < 1) : tilt q*liveF q = bF q := by
  obtain ⟨_,_,h,_,e,f⟩ := ClockFive.limits (show 0 < q by linarith) qh
  have p := sub_pos.mpr h
  rw [tilt,liveF_eq,← f,bF_eq]
  rw [div_mul_eq_mul_div,div_eq_iff (mul_pos (show (0:ℝ) < 21/50 by norm_num) p).ne']
  linear_combination (1-elapsed q)*(269/500+461/1000*(q+ClockGuard.lift q))*e

lemma denom_pos (ql : 1/5 ≤ q) (qh : q < 1) (th : t < 1) : 0 < denomF q t := by
  rw [denomF,← tilt_eq ql qh,one_eq,show (cst 1 1:ℝ)=1/2 by norm_num [cst]]
  exact add_pos_of_pos_of_nonneg (live_pos ql)
    (mul_nonneg (by linarith) (mul_nonneg (tilt_nonneg ql qh) (live_pos ql).le))

lemma axis_pos (ql : 1/5 ≤ q) (qh : q < 1) (th : t < 1) : 0 < axis q t :=
  mul_pos (denom_pos ql qh th) (hpos ql)
lemma kpos (ql : 1/5 ≤ q) (qh : q < 1) : 0 < kF q := by
  rw [kF_eq]; exact (ClockFive.limits (by linarith) qh).1

def crossAt (q t : ℝ) := joinF q t/denomF q t
lemma join_eq (ql : 1/5 ≤ q) (qh : q < 1) (th : t < 1) :
    joinF q t = denomF q t*crossAt q t :=
  (mul_div_cancel₀ _ (denom_pos ql qh th).ne').symm

lemma jointV_eq (ql : 1/5 ≤ q) (qh : q < 1) (th : t < 1) :
    jointV q t = denomF q t*line (dg q) (tilt q) (crossAt q t) := by
  rw [jointV,line,← kF_eq,← tilt_eq ql qh]
  have e := join_eq ql qh th
  rw [joinF] at e ⊢
  linear_combination -(tilt q)*e

lemma cross_eq (ql : 1/5 ≤ q) (qh : q < 1) (th : t < 1) :
    line (dg q) (tilt q) (crossAt q t) = seam t (crossAt q t) := by
  apply mul_left_cancel₀ (denom_pos ql qh th).ne'
  rw [← jointV_eq ql qh th,seam,← mul_div_assoc,eq_div_iff (show 1-t/2 ≠ 0 by linarith),
    mul_sub (denomF q t),← join_eq ql qh th]
  simp only [jointV,joinF,denomF,one_eq,cst]; push_cast; ring

lemma max_eq_line (ql : 1/5 ≤ q) (qh : q < 1) :
    maxF q = hF q*line (dg q) (tilt q) (frontier q) := by
  rw [maxF,kF_eq,gF_eq,← tilt_eq ql qh,liveF,line,ClockTangent.frontier]; ring

def rowAt (q t : ℝ) (i : Fin 8) := ends q t (crossAt q t) 0 i

lemma basis_eq (ql : 1/5 ≤ q) (qh : q < 1) (th : t < 1) (i : Fin 8) :
    basisF q t i = fun j => axis q t*rowAt q t i j := by
  have u : joinF q t*hF q = axis q t*crossAt q t := by rw [join_eq ql qh th,axis]; ring
  have v : jointV q t*hF q = axis q t*line (dg q) (tilt q) (crossAt q t) := by
    rw [jointV_eq ql qh th,axis]; ring
  have m : maxF q*denomF q t = axis q t*line (dg q) (tilt q) (frontier q) := by
    rw [max_eq_line ql qh,axis]; ring
  funext j
  fin_cases i <;> fin_cases j <;>
    norm_num [basisF,obsF,planeF,rowAt,ends,obs,half_eq,zero_eq,one_eq,kF_eq,lowF_eq,u,v,m,
      plane,cst] <;> ring

lemma alive_eq (ql : 1/5 ≤ q) (qh : q < 1) (th : t < 1) (i : Fin 8) :
    alive q t i = globalF q t*X q (rowAt q t i) := by
  obtain ⟨_,_,_,_,e,_⟩ := ClockFive.limits (show 0 < q by linarith) qh
  rw [alive,basis_eq ql qh th,globalF,kF_eq,nF_eq,← e,X]
  ring

lemma inert_eq (ql : 1/5 ≤ q) (qh : q < 1) (th : t < 1) (i : Fin 8) :
    inert q t i = globalF q t*B q (rowAt q t i) := by
  obtain ⟨_,_,_,_,_,f⟩ := ClockFive.limits (show 0 < q by linarith) qh
  rw [inert,alive_eq ql qh th,basis_eq ql qh th,globalF,kF_eq,liveF_eq,← f,B]
  ring

end
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockFive ClockExit ClockTangent
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def size (m : Sheet) : ℕ := if m.compact then 4 else 3

def uses (n : ℕ) : List ℤ → List (Fin 5 × Fin 5 × Fin 5) → Bool
  | v :: vs, i :: is =>
    (v == 0 || decide (i.1.val < n ∧ i.2.1.val < n ∧ i.2.2.val < n)) && uses n vs is
  | _, _ => true

def shape (m : Sheet) : Prop :=
  ∀ s f j, j < 5 → uses (size m) (m.t.tab s f j) (indices j) = true ∧
    (m.t.tab s false j).length = (m.t.tab s true j).length

structure Valid (n : ℕ) (F : Plane) : Prop where
  lin : straight F
  cy : cycles F
  sw : ∀ a b c, F a b c = F b a c
  eq : ∀ a b c d, (∀ i : Fin 5, i.val < n → a i = d i) → F a b c = F d b c

lemma valid_comb {n : ℕ} (l : List ℤ) (I) (h : uses n l I = true) :
    Valid n (fun a b c => comb one 0 a b c (scalars l) I) := by
  rw [one_eq]
  refine ⟨pl_straight _ _,pl_cycle _ _,pl_swap _ _,?_⟩
  intro a b c d eq
  induction l generalizing I with
  | nil => simp [scalars,comb]
  | cons v l ih =>
    cases I with
    | nil => simp [comb]
    | cons i I =>
      simp only [uses,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      have e := ih I h.2
      simp only [scalars,List.map_cons,comb] at e ⊢
      rw [e]
      rcases h.1 with rfl|⟨h0,h1,h2⟩
      · simp [cst]
      · rw [sym3,eq i.1 h0,eq i.2.1 h1,eq i.2.2 h2,sym3]

namespace Valid
variable {n : ℕ} {F G : Plane}

lemma smul (h : Valid n F) (s : ℝ) : Valid n (fun a b c => s*F a b c) := by
  refine ⟨?_,fun a b c => congrArg _ (h.cy a b c),fun a b c => congrArg _ (h.sw a b c),
    fun a b c d eq => congrArg _ (h.eq a b c d eq)⟩
  simpa using straight_comb s 0 h.lin h.lin

lemma add (h : Valid n F) (g : Valid n G) : Valid n (fun a b c => F a b c+G a b c) := by
  refine ⟨?_,fun a b c => congrArg₂ (·+·) (h.cy a b c) (g.cy a b c),
    fun a b c => congrArg₂ (·+·) (h.sw a b c) (g.sw a b c),
    fun a b c d eq => congrArg₂ (·+·) (h.eq a b c d eq) (g.eq a b c d eq)⟩
  simpa using straight_comb 1 1 h.lin g.lin

lemma sub (h : Valid n F) (g : Valid n G) : Valid n (fun a b c => F a b c-G a b c) := by
  simpa only [sub_eq_add_neg,neg_one_mul] using h.add (g.smul (-1))

lemma interpolate (h : Valid n F) (g : Valid n G) (u : ℝ) :
    Valid n (fun a b c => interp u (F a b c) (G a b c)) := by
  simpa only [interp,mul_comm u] using h.add ((g.sub h).smul u)

lemma div (h : Valid n F) (Y : ℝ) : Valid n (fun a b c => F a b c/Y) := by
  simpa only [div_eq_mul_inv,mul_comm Y⁻¹] using h.smul Y⁻¹

lemma all_eq (h : Valid n F) {a b c a' b' c' : Row}
    (ha : ∀ i : Fin 5, i.val < n → a i = a' i)
    (hb : ∀ i : Fin 5, i.val < n → b i = b' i)
    (hc : ∀ i : Fin 5, i.val < n → c i = c' i) :
    F a b c = F a' b' c' := by
  rw [h.eq a b c a' ha,h.cy a' b c,h.eq b c a' b' hb,h.cy b' c a',h.eq c a' b' c' hc,h.cy]

lemma smul3 (h : Valid n F) (s : ℝ) (a b c : Row) :
    F (fun j => s*a j) (fun j => s*b j) (fun j => s*c j) = s^3*F a b c := by
  have sc (a b c : Row) : F (fun j => s*a j) b c = s*F a b c := by
    obtain ⟨u,e⟩ := h.lin b c
    simp only [e,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [sc,h.cy,sc,h.cy _ _ a,sc,h.cy _ a b]
  ring

end Valid

def rowP (m : Sheet) (u v : ℝ) (j : ℕ) : Plane := fun a b c => rowsF m.t u v a b c j
def rawB (m : Sheet) (u v : ℝ) (p : ℕ) : Plane :=
  fun a b c =>
    let h := rowsF m.t u v a b c
    match p with
    | 0 => bend0 h
    | 1 => bend1 h
    | _ => bend2 h

def cent (m : Sheet) (u v Y : ℝ) : Plane := fun a b c => linF (rowsF m.t u v a b c)/Y
def cost (m : Sheet) (u v Y : ℝ) : Plane := fun a b c => target m u v a b c/Y
def curv (m : Sheet) (u v Y : ℝ) (p : ℕ) : Plane := fun a b c => rawB m u v p a b c/Y

lemma row_good {m : Sheet} (h : shape m) (u v : ℝ) (j : ℕ) (hj : j < 5) :
    Valid (size m) (rowP m u v j) := by
  have g (a b) := valid_comb _ _ (h a b j hj).1
  exact ((g false false).interpolate (g false true) u).interpolate
    ((g true false).interpolate (g true true) u) v

lemma lin_good {m : Sheet} (h : shape m) (u v : ℝ) :
    Valid (size m) (fun a b c => linF (rowsF m.t u v a b c)) :=
  (((row_good h u v 1 (by decide)).sub (row_good h u v 2 (by decide))).sub
    (row_good h u v 3 (by decide))).sub (row_good h u v 4 (by decide))

lemma raw_good {m : Sheet} (h : shape m) (u v : ℝ) (p : ℕ) :
    Valid (size m) (rawB m u v p) := by
  have h2 := row_good h u v 2 (by decide)
  have h3 := row_good h u v 3 (by decide)
  have h4 := row_good h u v 4 (by decide)
  match p with
  | 0 => exact h2
  | 1 => exact h2.add (h3.smul (cst 3 1))
  | _+2 => exact (h2.add (h3.smul (cst 3 0))).add (h4.smul (cst 6 0))

lemma target_good {m : Sheet} (h : shape m) (u v : ℝ) : Valid (size m) (target m u v) :=
  ((((row_good h u v 0 (by decide)).add ((lin_good h u v).smul
    (act m.t (qAt m.t u) (dAt m.t v)))).add
    ((raw_good h u v 0).smul (amount m u v one (cst (-2) 2) (cst 1 5)))).add
    ((raw_good h u v 1).smul (amount m u v (cst 0 0) (cst 2 2) (cst (-1) 2)))).add
    ((raw_good h u v 2).smul (amount m u v (cst 0 0) (cst 0 0) (cst 1 5)))

lemma cost_good {m : Sheet} (h : shape m) (u v Y : ℝ) : Valid (size m) (cost m u v Y) :=
  (target_good h u v).div Y

lemma curv_good {m : Sheet} (h : shape m) (u v Y : ℝ) (p : ℕ) : Valid (size m) (curv m u v Y p) :=
  (raw_good h u v p).div Y

end
end ClockGrid
end

section
namespace ClockGrid
open LateSign ClockFive ClockExit ClockTangent
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

def price₀ (m : Sheet) (u v : ℝ) := amount m u v 1 (-(2/3)) (1/6)
def price₁ (m : Sheet) (u v : ℝ) := amount m u v 0 (2/3) (-(1/3))
def price₂ (m : Sheet) (u v : ℝ) := amount m u v 0 0 (1/6)

lemma pl_line (l r : List ℝ) (I) (x : ℝ) (a b c : Row) (hl : l.length = r.length) :
    pl (lineL x l r) I a b c = pl l I a b c + x*pl r I a b c := by
  unfold pl
  induction l generalizing I r with
  | nil => cases r <;> simp_all [lineL,comb,cst]
  | cons y l ih =>
    cases r with
    | nil => simp at hl
    | cons z r =>
      cases I with
      | nil => simp [lineL,comb,cst]
      | cons i I =>
        simp only [lineL,comb,ih r I (by simpa using hl)]
        ring

lemma combine_scale {m : Sheet} (h : shape m) (u v x : ℝ) (eq : (1+x)*u = x) (a b c : Row)
    (j : ℕ) (hj : j < 5) :
    combine m.t x (1-v) v j a b c = (1+x)*rowsF m.t u v a b c j := by
  have len (s : Bool) : (scalars (α:=ℝ) (m.t.tab s false j)).length =
      (scalars (α:=ℝ) (m.t.tab s true j)).length := by
    simpa only [scalars,List.length_map] using (h s false j hj).2
  let f := fun s r => pl (scalars (m.t.tab s r j)) (indices j) a b c
  simp only [combine,fieldAt,prices,pl_line _ _ _ _ _ _ _ (len _),rowsF,one_eq,comb_pl,interp]
  linear_combination ((1-v)*(f false false-f false true)+v*(f true false-f true true))*eq

lemma eval_scale {m : Sheet} (h : shape m) (u v x t : ℝ) (eq : (1+x)*u = x) (a b c : Row) :
    evalMix m.t x (1-v) v t a b c = (1+x)*poly5 1 t (rowsF m.t u v a b c) := by
  have e := combine_scale h u v x eq a b c
  simp only [evalMix,poly5,e 0 (by decide),e 1 (by decide),e 2 (by decide),e 3 (by decide),e 4 (by decide)]
  ring

lemma total_eq (m : Sheet) (u v : ℝ) (A : ℕ → ℝ) :
    totalF m u v A = A 0+act m.t (qAt m.t u) (dAt m.t v)*linF A+
      price₀ m u v*bend0 A+price₁ m u v*bend1 A+price₂ m u v*bend2 A := by
  unfold totalF price₀ price₁ price₂
  rw [one_eq,show (cst (-2) 2:ℝ) = -(2/3) by norm_num [cst],
    show (cst 1 5:ℝ) = 1/6 by norm_num [cst],show (cst 0 0:ℝ) = 0 by norm_num [cst],
    show (cst 2 2:ℝ) = 2/3 by norm_num [cst],show (cst (-1) 2:ℝ) = -(1/3) by norm_num [cst]]

lemma identify (m : Sheet) (u v t Y Z : ℝ) (a b c : Row) (zp : 0 < Z) (yp : 0 < Y)
    (hy : Y = 1-Z*act m.t (qAt m.t u) (dAt m.t v)) :
    cost m u v Y a b c+(t-(1-Y)/Z)*cent m u v Y a b c+
      ClockCurve.left (price₀ m u v) t*curv m u v Y 0 a b c+
      ClockCurve.middle (price₁ m u v) t*curv m u v Y 1 a b c+
      ClockCurve.right (price₂ m u v) t*curv m u v Y 2 a b c =
    poly5 1 t (rowsF m.t u v a b c)/Y := by
  have ez : (1-Y)/Z = act m.t (qAt m.t u) (dAt m.t v) := by
    rw [hy,sub_sub_cancel,mul_div_cancel_left₀ _ zp.ne']
  simp only [ez,cost,cent,curv,rawB,target,total_eq,ClockCurve.left,ClockCurve.middle,
    ClockCurve.right,quart,bend0,bend1,bend2,linF,poly5,cst]
  push_cast
  field_simp
  ring

lemma survival (m : Tile) (q v : ℝ) : survMix m q (1-v) v = 1-ClockEcho.elapsed q*act m q (dAt m v) := by
  simp only [survMix,Yend,level,act,dAt,lowF_eq,kF_eq,interp,H,one_eq,cst]
  rcases m.band with _|(_|b) <;> push_cast <;> ring

lemma prefix_bound {m : Sheet} (h : shape m) (h0 : ordered m.t false = true) (h1 : ordered m.t true = true)
    (u v : ℝ) (ul : 0 ≤ u) (uu : u < 1) (vl : 0 ≤ v) (vu : v ≤ 1)
    {q Y : ℝ} (ql : 1/5 ≤ q) (qh : q < 1) (eq : qAt m.t u = q) (yp : 0 < Y)
    (hy : Y = 1-ClockEcho.elapsed q*act m.t q (dAt m.t v)) (t : ℝ) (a b c : Row) (tl : 0 ≤ t) (tu : t ≤ 1)
    (ha : pin a) (hb : pin b) (hc : pin c) (ab : a 1 ≤ b 1) (bc : b 1 ≤ c 1) :
    kernel Y (gammaAt m.t u) (ClockEcho.elapsed q*t) (ClockEcho.elapsed q*a 1) (ClockEcho.elapsed q*b 1)
      (ClockEcho.elapsed q*c 1) (ClockEcho.elapsed q)+77/1000000000000 ≤
      cost m u v Y a b c+(t-(1-Y)/ClockEcho.elapsed q)*cent m u v Y a b c+
      ClockCurve.left (price₀ m u v) t*curv m u v Y 0 a b c+
      ClockCurve.middle (price₁ m u v) t*curv m u v Y 1 a b c+
      ClockCurve.right (price₂ m u v) t*curv m u v Y 2 a b c := by
  obtain ⟨k,z,_,_,e,_⟩ := ClockFive.limits (show 0 < q by linarith) qh
  let x := u/(1-u)
  have p := sub_pos.mpr uu
  have hx : 0 ≤ x := div_nonneg ul p.le
  have ep : 0 < 1+x := by linarith
  have ex : (1+x)*u=x := by unfold x; field_simp; ring
  have scal (s t : ℝ) : (1+x)*interp u s t = s+t*x := by
    unfold interp; linear_combination (t-s)*ex
  have hq : tick m.t x = (1+x)*q := by rw [← eq,qAt,scal,tick]
  have hg : gamma m.t x = gammaAt m.t u := by
    rw [gamma,gammaAt,div_eq_iff ep.ne',mul_comm _ (1+x),scal,gam]
  have hy' : survMix m.t q (1-v) v = Y := by rw [survival,←hy]
  have f := at_rows m.t h0 h1 x q (1-v) v hx k z e hq (sub_nonneg.mpr vu) vl (by ring)
    (hy'.symm ▸ yp) t a b c tl tu ha hb hc ab bc
  dsimp only at f
  rw [hy',hg,eval_scale h u v x t ex] at f
  rw [identify m u v t Y _ a b c z yp (by rw [eq,← hy]),le_div_iff₀ yp,mul_comm _ Y]
  exact le_of_mul_le_mul_left f ep

end
end ClockGrid
end

open ClockGrid LateSign ClockFive ClockExit ClockTangent in
theorem condorcet_clock_quartic_atom_cover {m : Sheet} (h : shape m) (h0 : ordered m.t false = true) (h1 : ordered m.t true = true)
    (u v : ℝ) (ul : 0 ≤ u) (uu : u < 1) (vl : 0 ≤ v) (vu : v ≤ 1)
    {q Y : ℝ} (ql : 1/5 ≤ q) (qh : q < 1) (eq : qAt m.t u = q) (yp : 0 < Y)
    (hy : Y = 1-ClockEcho.elapsed q*act m.t q (dAt m.t v)) (t : ℝ) (a b c : Row) (tl : 0 ≤ t) (tu : t ≤ 1)
    (ha : pin a) (hb : pin b) (hc : pin c) (ab : a 1 ≤ b 1) (bc : b 1 ≤ c 1) :
    kernel Y (gammaAt m.t u) (ClockEcho.elapsed q*t) (ClockEcho.elapsed q*a 1) (ClockEcho.elapsed q*b 1)
      (ClockEcho.elapsed q*c 1) (ClockEcho.elapsed q)+77/1000000000000 ≤
      cost m u v Y a b c+(t-(1-Y)/ClockEcho.elapsed q)*cent m u v Y a b c+
      ClockCurve.left (price₀ m u v) t*curv m u v Y 0 a b c+
      ClockCurve.middle (price₁ m u v) t*curv m u v Y 1 a b c+
      ClockCurve.right (price₂ m u v) t*curv m u v Y 2 a b c := by
  exact ClockGrid.prefix_bound h h0 h1 u v ul uu vl vu ql qh eq yp hy t a b c tl tu ha hb hc ab bc
