import AFTD.Prelude

/-!
# not_ulam_sign_alignment

Topic: combinatorics   Node: 27fd15e2a3fa

Provenance: original. Related work: OP-4544, IN-4040. Conjecture 1 of arXiv:2403.02276 for common length three, arXiv:2612.40620 Section 6. Auxiliary rank question ulam_mean_rank_spread. See state/campaigns/ulam_three_anticode/rank-projection.md. The papers do not assert the auxiliary statements.

For the explicitly defined UAlign.tally, UAlign.score and UAlign.fixed there are natural s,t both positive with (tally (s+t) 0).count strictly less than (tally s t).count and score (s+t) 0 strictly less than score s t. Also there is a natural t≥3 with fixed t 0 strictly less than fixed 0 t. These are arithmetic statements about the three-gap multinomial tally. A distinguished first-gap voter needs at least one further vote from s first-gap or t last-gap voters, or all those other voters must vote. The score subtracts the spread of doubled rank totals from 3(s+t+4) times the count. The fixed score uses the doubled right-mark total minus the doubled distinguished-voter total in place of the spread.
-/

namespace UAlign
-- Numbers of labels of one kind in the first, middle and last gaps.
structure Part where
  a : ℕ
  b : ℕ
  c : ℕ

def parts (m : ℕ) :=
  (List.range (m+1)).flatMap fun a =>
    (List.range (m-a+1)).map fun b => Part.mk a b (m-a-b)

def choose (u : Part) := (u.a+u.b+u.c).choose u.a * (u.b+u.c).choose u.b

structure Record where
  count : ℕ
  left : ℕ
  right : ℕ
  center : ℕ
  pos : ℕ
  neg : ℕ

def combine (u v : Record) : Record :=
  ⟨u.count+v.count, u.left+v.left, u.right+v.right, u.center+v.center,
    u.pos+v.pos, u.neg+v.neg⟩

def zero : Record := ⟨0,0,0,0,0,0⟩

-- w describes a single distinguished voter. It votes in the first gap.
def cell (u v w : Part) : Record :=
  let a := u.a+v.a+w.a
  let b := u.b+v.b+w.b
  let c := u.c+v.c+w.c
  if (w.a = 1 ∧ 0 < u.a + v.c) ∨ u.b+u.c+v.a+v.b = 0 then
    let m := choose u * choose v * a.factorial * b.factorial * c.factorial
    let mass (r : Part) :=
      m * (r.a*(a-1) + r.b*(2*a+b+1) + r.c*(2*a+2*b+c+3))
    ⟨m,m*(2*a),m*(2*a+2*b+2),mass w,mass u,mass v⟩
  else zero

def tally (s t : ℕ) : Record :=
  let rows := (parts s).flatMap fun u =>
    (parts t).flatMap fun v => (parts 1).map (cell u v)
  rows.foldl combine zero

def ranks (s t : ℕ) (u : Record) : List ℕ :=
  [u.left,u.right,u.center] ++ (if s = 0 then [] else [u.pos/s]) ++
    (if t = 0 then [] else [u.neg/t])

def score (s t : ℕ) :=
  let u := tally s t
  let r := ranks s t u
  3 * (s+t+4) * u.count + r.foldl min u.left - r.foldl max u.left

def fixed (s t : ℕ) :=
  let u := tally s t
  3 * (s+t+4) * u.count + u.center - u.right

end UAlign

open UAlign

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem not_ulam_sign_alignment :
    (∃ s t : ℕ, 0 < s ∧ 0 < t ∧ (tally (s+t) 0).count < (tally s t).count ∧
      UAlign.score (s+t) 0 < UAlign.score s t) ∧
    (∃ t : ℕ, 3 ≤ t ∧ UAlign.fixed t 0 < UAlign.fixed 0 t) := by
  constructor
  · refine ⟨5,2,?_⟩
    decide
  · refine ⟨3,?_⟩
    decide
