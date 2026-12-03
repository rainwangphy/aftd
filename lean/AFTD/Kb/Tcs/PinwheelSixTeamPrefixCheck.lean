import AFTD.Prelude
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# pinwheel_six_team_prefix_check

Topic: algorithms   Node: 43b7a999b2fb

Provenance: helper lemma. Finite proof reduction for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 48951 and 49041.

Run the finite six-team pinwheel prefix test for first period p and every team size from one through p minus one. It checks density, two special prefixes, seven calendar templates, and strict prefix-fold inequalities at certified next-period cutoffs. A true value certifies that the search has closed every branch for that first period.
-/

section
set_option autoImplicit false
namespace SixTree2742

abbrev Team := Nat × Nat
structure Fr where
  n : Nat
  d : Nat
deriving Repr

def plus (a b : Fr) : Fr := ⟨a.n*b.d+b.n*a.d,a.d*b.d⟩
def times (a b : Fr) : Fr := ⟨a.n*b.n,a.d*b.d⟩
def diff (a b : Fr) : Fr := ⟨a.n*b.d-b.n*a.d,a.d*b.d⟩
def less (a b : Fr) : Bool := a.n*b.d < b.n*a.d
def lim : Nat → Fr
  | 0 | 1 | 2 => ⟨1,1⟩
  | 3 => ⟨13,12⟩
  | 4 => ⟨139,120⟩
  | 5 => ⟨869,720⟩
  | _ => ⟨30221,24480⟩
def target := lim 6
def sum (f : Team → Fr) : List Team → Fr
  | [] => ⟨0,1⟩
  | t::ts => plus (f t) (sum f ts)
def rate (t : Team) : Fr := ⟨t.2,t.1⟩
def q (a t : Team) := (t.1*(a.1-a.2)+a.1-1)/a.1
def fracAfter (a t : Team) : Fr := ⟨t.2,q a t⟩
def others (a : Team) (ts : List Team) := ts.filter (fun t => t.1 != a.1)
def distinct (l : List Nat) := l.eraseDups.length
def gain (a : Team) (m : Nat) : Fr := ⟨(a.1-a.2)*m+(a.1-1),a.1*m⟩

structure Row where
  pivot : Team
  fixed : Fr
  cap : Fr

def row (rem : Nat) (a : Team) (ts : List Team) : Row :=
  let rest := others a ts
  ⟨a,sum (fracAfter a) rest,lim (rem+distinct (rest.map (q a)))⟩

def pass (raw : Fr) (m : Nat) (r : Row) : Bool :=
  let g := gain r.pivot m
  less r.fixed r.cap && less (plus target (times g r.fixed)) (plus raw (times g r.cap))

/-- The search verifies the proposed endpoint with the original inequality. -/
def hint (raw : Fr) (r : Row) : Nat :=
  if !less r.fixed r.cap then 1 else
  let a := r.pivot
  let spare := diff r.cap r.fixed
  let gap := diff target (plus raw (times ⟨a.1-a.2,a.1⟩ spare))
  let error := times ⟨a.1-1,a.1⟩ spare
  if gap.n=0 then 72 else
    let d := error.d*gap.n
    max 1 ((error.n*gap.d+d-1)/d)

def endpoint (raw : Fr) (rs : List Row) : Nat :=
  rs.foldl (fun v r => min v (hint raw r)) 72

def within (ts : List Team) (b : Nat) : Nat :=
  (ts.map (fun t => if t.1 ≤ b then t.2 else 0)).sum
def fits (ts : List Team) : Bool :=
  let c := within ts
  (2 ≤ c 4 && 4 ≤ c 8 && 7 ≤ c 12) ||
  (1 ≤ c 3 && 2 ≤ c 4 && 4 ≤ c 5 && 5 ≤ c 8) ||
  (3 ≤ c 5 && 6 ≤ c 7 && 7 ≤ c 15) ||
  (1 ≤ c 4 && 5 ≤ c 7 && 8 ≤ c 14) ||
  (1 ≤ c 4 && 5 ≤ c 7 && 7 ≤ c 9) ||
  (1 ≤ c 4 && 4 ≤ c 7 && 5 ≤ c 10 && 6 ≤ c 11 && 9 ≤ c 16) ||
  (1 ≤ c 4 && 4 ≤ c 7 && 6 ≤ c 9 && 10 ≤ c 28)
def core : List Team := [(5,3),(3,1)]
def terminal : List Team := [(17,1),(9,1),(5,1),(3,1),(2,1)]
def top (ts : List Team) := (ts.headD (0,0)).1

def walk : Nat → List Team → Bool
  | 0,ts =>
    less (sum rate ts) target ||
    ts.any (fun a => let r := row 0 a ts; !less r.fixed r.cap) ||
    ts.any (fun a => fits (others a ts))
  | r+1,ts =>
    let raw := sum rate ts
    !less raw (lim ts.length) || ts == core || ts == terminal ||
    (let rows := ts.map (fun t => row (r+1) t ts)
     let bound := endpoint raw rows
     let low := top ts + 1
     !(rows.all (pass raw low)) || fits ts ||
     (!(rows.all (pass raw bound)) &&
       (List.range (bound-low)).all fun i =>
         let p := low+i
         (List.range (p-1)).all fun j => walk r ((p,j+1)::ts)))

def root (p : Nat) := (List.range (p-1)).all fun i => walk 5 [(p,i+1)]

end SixTree2742
end

section
namespace SixTree2742

def band (r : Nat) (ts : List Team) (p : Nat) : Bool :=
  (List.range (p-1)).all fun j=>walk r ((p,j+1)::ts)

def rootsBeyond (p : Nat) : Bool :=
  (List.range (p-2)).all fun k=>walk 5 [(p,k+2)]

theorem combine_root (p : Nat) (hs : walk 5 [(p,1)]=true) (hr : rootsBeyond p=true) : root p=true := by
  apply List.all_eq_true.mpr
  intro k hk
  cases k with
  | zero => exact hs
  | succ k =>
    have h:=List.mem_range.mp hk
    exact List.all_eq_true.mp hr k (List.mem_range.mpr (by omega))

def ceilNext (r : Nat) (ts : List Team) := endpoint (sum rate ts) (ts.map fun t=>row (r+1) t ts)
def upperTest (r : Nat) (ts : List Team) :=
  (ts.map fun t=>row (r+1) t ts).all (pass (sum rate ts) (ceilNext r ts))

theorem combine_bands (r : Nat) (ts : List Team) (stop : upperTest r ts=false)
    (hs : ∀ k : Fin (ceilNext r ts-(top ts+1)), band r ts (top ts+1+k.val)=true) :
    walk (r+1) ts=true := by
  have allBands : (List.range (ceilNext r ts-(top ts+1))).all (fun k=>band r ts (top ts+1+k))=true :=
    List.all_eq_true.mpr fun k hk=>hs ⟨k,List.mem_range.mp hk⟩
  simp only [walk]
  unfold upperTest at stop
  unfold band at allBands
  unfold ceilNext at allBands stop
  rw [stop,allBands]
  simp

end SixTree2742
end

def pinwheel_six_team_prefix_check (p : ℕ) : Bool := SixTree2742.root p
