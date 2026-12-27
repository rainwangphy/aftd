import AFTD.Prelude

/-!
# ef1_four_link_incompatible

Topic: fair_division   Node: f5c8a0152f67

Provenance: helper lemma. Local obstruction on the OP-4560 route via one secretive agent, experiments 82287, 82333 and 82338. Inspired by the link method in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The bases of the four slots stay fixed throughout this test.

For three observers ranking four fixed slots with four movable items, there are ranks such that every full placement has a nonempty set of observers collectively accepting at most as many slots as observers in that set. Acceptance allows one deletion in total from the movable items in each comparison. Yet the positions with just item three in slot 3 or just item one in slot 2 each give three distinct favorite slots, and the two specified octahedra always have different ray crossing parities. At a one-pending position use the three favorite slots as the vote profile. A common rule at two-pending positions may select the original or any child profile. Masses are 15 for unanimity, 11 and 4 for a split, and 0,4,5,6 translated by xor with the missing slot for three distinct favorites. Count strict interior hits along the ray through (−3,1,3) after centering the first three masses. The two sets of axes are (23,13,03) and (13,13,03).
-/

namespace EfLink
abbrev Pos := ℕ × ℕ × ℕ × ℕ
abbrev Vote := ℕ × ℕ × ℕ
abbrev Vec := ℤ × ℤ × ℤ
abbrev Tri := Pos × Pos × Pos
abbrev Table := ℕ × ℕ × ℕ

def slots : List ℕ := [0,1,2,3]

def mask (p : Pos) (s : ℕ) : ℕ :=
  (if p.1 = s then 1 else 0) + (if p.2.1 = s then 2 else 0) +
  (if p.2.2.1 = s then 4 else 0) + (if p.2.2.2 = s then 8 else 0)

def rank (u x : ℕ) : ℕ := (u >>> (6*x)) % 64
def pack (p : Pos) (s : ℕ) := 16*s + mask p s

def children (p : Pos) : List Pos :=
  let (a,b,c,d) := p
  (if a = 4 then slots.map (·,b,c,d) else []) ++
  (if b = 4 then slots.map (a,·,c,d) else []) ++
  (if c = 4 then slots.map (a,b,·,d) else []) ++
  (if d = 4 then slots.map (a,b,c,·) else [])

def winner (u : ℕ) (p : Pos) : ℕ :=
  let best := fun x y => if rank u (pack p x) < rank u (pack p y) then y else x
  best (best 0 1) (best 2 3)

def votes (u : Table) (p : Pos) : Vote := (winner u.1 p,winner u.2.1 p,winner u.2.2 p)

def choices (u : Table) (p : Pos) := (p :: children p).map (votes u)

def acceptable (u x y : ℕ) : Bool :=
  rank u y ≤ rank u x ||
  slots.any fun i => ((x >>> i) % 2 == 1 && rank u y ≤ rank u (x - (1 <<< i))) ||
    ((y >>> i) % 2 == 1 && rank u (y - (1 <<< i)) ≤ rank u x)

def support (u : ℕ) (p : Pos) : ℕ :=
  ((slots.filter fun s => slots.all fun t => acceptable u (pack p s) (pack p t)).map
    fun s => 1 <<< s).sum

def size (s : ℕ) := s % 2 + (s >>> 1) % 2 + (s >>> 2) % 2 + (s >>> 3) % 2

def blocked (u : Table) (p : Pos) : Bool :=
  let x := support u.1 p
  let y := support u.2.1 p
  let z := support u.2.2 p
  size x ≤ 1 || size y ≤ 1 || size z ≤ 1 ||
    size (x ||| y) ≤ 2 || size (x ||| z) ≤ 2 || size (y ||| z) ≤ 2 || size (x ||| y ||| z) ≤ 3

def obstruction (u : Table) (a : ℕ) : Bool :=
  slots.all fun b => slots.all fun c => slots.all fun d => blocked u (a,b,c,d)

def distinct (w : Vote) : Bool := w.1 != w.2.1 && w.1 != w.2.2 && w.2.1 != w.2.2

def frequency (w : Vote) (s : ℕ) := (if w.1 = s then 1 else 0) +
  (if w.2.1 = s then 1 else 0) + (if w.2.2 = s then 1 else 0)

def mass (w : Vote) (s : ℕ) : ℕ :=
  if distinct w then
    let r := 6 - (w.1 + w.2.1 + w.2.2)
    if s = r then 0 else 3 + (s ^^^ r)
  else
    match frequency w s with
    | 0 => 0
    | 1 => 4
    | 2 => 11
    | _ => 15

def vec (w : Vote) : Vec :=
  let f := fun s => 4*(mass w s : ℤ) - 15
  (f 0,f 1,f 2)

def det (a b c : Vec) : ℤ :=
  let (x,y,z) := a
  let (i,j,k) := b
  let (p,q,r) := c
  x*(j*r-k*q) + y*(k*p-i*r) + z*(i*q-j*p)

def hit (x y z : Vote) : Bool :=
  let a := vec x
  let b := vec y
  let c := vec z
  let d := det a b c
  let h : Vec := (-3,1,3)
  0 < det a b h * d && 0 < det b c h * d && 0 < det c a h * d

def place (b : Bool) (x y z : ℕ) : Pos :=
  if b then (x,y,3,z) else (2,x,y,z)

def faces (b : Bool) (corners : Bool) : List Tri :=
  let p := place b
  (if b then [2,3] else [1,3]).flatMap fun x => [1,3].flatMap fun y => [0,3].flatMap fun z =>
    let xy := p x y 4
    let xz := p x 4 z
    let yz := p 4 y z
    if corners then [(p x 4 4,xy,xz),(p 4 y 4,yz,xy),(p 4 4 z,xz,yz)]
    else [(xy,yz,xz)]

def count (u : Table) (f : Pos → Vote) (ts : List Tri) :=
  (ts.map fun t => hit (f t.1) (votes u t.2.1) (votes u t.2.2)).count true

def degree (u : Table) (f : Pos → Vote) (b : Bool) :=
  (count u (votes u) (faces b false) + count u f (faces b true)) % 2

def incident (u : Table) (f : Pos → Vote) :=
  ∀ b, ∀ t ∈ faces b true, f t.1 ∈ choices u t.1

def shared : Pos := (2,4,3,4)
def special (w : Vote) : Bool := frequency w 1 == 2 && frequency w 3 == 1

def corner (a : Bool) (t : Tri) : Bool :=
  a && t.1 == shared && ((t.2.1 == (2,3,3,4) && t.2.2 == (2,4,3,3)) ||
    (t.2.2 == (2,3,3,4) && t.2.1 == (2,4,3,3)))

def check (u : Table) (b : Bool) := (faces b true).all fun t =>
  (choices u t.1).all fun w =>
    hit w (votes u t.2.1) (votes u t.2.2) == corner (special w) t

lemma calcCount (u : Table) (f : Pos → Vote) (b : Bool)
    (hf : incident u f) (ht : check u b = true) :
    count u f (faces b true) = ((faces b true).map (corner (special (f shared)))).count true := by
  unfold count
  apply congrArg (List.count true)
  apply List.map_congr_left
  intro t h
  have hc := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ht t h) _ (hf b t h))
  rw [hc]
  by_cases hh : t.1 = shared
  · rw [hh]
  have e : (t.1 == shared) = false := by simpa using hh
  simp [corner,e]

def data : Table := (9858589186613703944449470164180527768460720768056240129806607457456820803827615116639503259453136540375486422464085, 36877455296089688012839295840870755851454393780005382302526484806882624019166415518621855693082345033730168669546130, 149195786555697136295429523187109355314859420040800198592433379153549343509992275931031669193589215688821523772945)

set_option maxHeartbeats 4000000 in
lemma checkAll : ∀ b, check data b = true := by
  intro b
  cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
lemma center : count data (votes data) (faces true false) = 1 ∧
    count data (votes data) (faces false false) = 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma failAll : slots.all (obstruction data) = true := by
  have ha : obstruction data 0 = true := by decide +kernel
  have hb : obstruction data 1 = true := by decide +kernel
  have hc : obstruction data 2 = true := by decide +kernel
  have hd : obstruction data 3 = true := by decide +kernel
  simp [slots,List.all_cons,ha,hb,hc,hd]

end EfLink

open EfLink in
theorem ef1_four_link_incompatible :
    ∃ u : Table, slots.all (obstruction u) = true ∧
      distinct (votes u (4,4,3,4)) = true ∧ distinct (votes u (2,4,4,4)) = true ∧
      ∀ f : Pos → Vote, incident u f → degree u f true ≠ degree u f false := by
  refine ⟨data,failAll,by decide +kernel,by decide +kernel,?_⟩
  intro f hf
  unfold degree
  rw [center.1,center.2,calcCount data f true hf (checkAll true),calcCount data f false hf (checkAll false)]
  cases special (f shared) <;> decide +kernel
