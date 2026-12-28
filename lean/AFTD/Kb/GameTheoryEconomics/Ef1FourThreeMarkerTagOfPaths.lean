import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_three_marker_tag_of_paths

Topic: fair_division   Node: 4551e2bc972d

Provenance: helper lemma. Open Question 1 in Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Four-slot parity approach and local tests from the AFTD campaign on ef1_arbitrary_valuations_four_agents, state/campaigns/ef1_arbitrary_valuations_four_agents/four-erasure-test.md.

On the packed three-marker boards, the 64 normalized Boolean path implications in EfRank.PathCase suffice for a statement about strict preferences and slot colors. Each of four slots carries its own base and a subset of three additional items. Each comparison can delete one of these items on either side or keep both bundles. Suppose that whenever the three observers can occupy three different slots passing the comparisons against every slot, every shortening of a spare has low bit and every shortening of an occupied bundle has high bit. At the four stages of a path of successive insertions take the majority favorite or the unused slot if the three favorites differ. If these labels are 0, 1, 2, 3 in order, there are one or two low bases. Some low base loses to any other low base by a two-observer majority, and there is a placement of the three items admitting this slot as spare.
-/

namespace EfRank

/-- The positive DIMACS literal i+1 has index i. A list of children declares
a conjunction of signed literals, so a disjunction uses the dual gate. -/
structure Network where
  children : ℕ → Option (List Sat.Literal)
  rule : Sat.Clause → Bool

def value (v : ℕ → Bool) : Sat.Literal → Bool
  | .pos i => v i
  | .neg i => !(v i)

def valuation (v : ℕ → Bool) : Sat.Valuation := fun i => v i = true

structure Valid (G : Network) (v : ℕ → Bool) : Prop where
  gate : ∀ i xs, G.children i = some xs → v i = xs.all (value v)
  rule : ∀ cl, G.rule cl = true → (valuation v).satisfies cl

def same : Sat.Literal → Sat.Literal → Bool
  | .pos i, .pos j => i == j
  | .neg i, .neg j => i == j
  | _, _ => false

theorem same_eq {x y : Sat.Literal} (h : same x y = true) : x = y := by
  cases x <;> cases y <;> simp [same] at h ⊢ <;> assumption

def opposite : List Sat.Literal → List Sat.Literal → Bool
  | [], [] => true
  | x :: xs, y :: ys => same x.negate y && opposite xs ys
  | _, _ => false

theorem opposite_eq {xs ys : List Sat.Literal} (h : opposite xs ys = true) :
    ys = xs.map Sat.Literal.negate := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons _ _ => exact (Bool.false_ne_true h).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (Bool.false_ne_true h).elim
    | cons y ys =>
      have hh := Bool.and_eq_true_iff.mp (show (same x.negate y && opposite xs ys) = true from h)
      rw [← same_eq hh.1, ih hh.2, List.map_cons]

/-- Use the output literal first. The forward clause selects a child.
The reverse clause lists all negated children in order. -/
def gateTest (G : Network) : Sat.Clause → Bool
  | .pos i :: ys =>
    match G.children i with
    | some xs => opposite xs ys
    | none => false
  | [.neg i, y] =>
    match G.children i with
    | some xs => xs.any (same y)
    | none => false
  | _ => false

def test (G : Network) (cl : Sat.Clause) : Bool := gateTest G cl || G.rule cl

theorem neg_value {v : ℕ → Bool} {x : Sat.Literal} (h : (valuation v).neg x) :
    value v x = false := by
  cases x <;> simp [Sat.Valuation.neg, valuation, value] at h ⊢ <;> assumption

theorem neg_value_flip {v : ℕ → Bool} {x : Sat.Literal} (h : (valuation v).neg x) :
    value v x.negate = true := by
  cases x <;> simp [Sat.Valuation.neg, Sat.Literal.negate, valuation, value] at h ⊢ <;> assumption

theorem sat_of_any {v : ℕ → Bool} {xs : List Sat.Literal} (h : xs.any (value v) = true) :
    (valuation v).satisfies xs := by
  induction xs with
  | nil => exact (Bool.false_ne_true h).elim
  | cons x xs ih =>
    intro hx
    exact ih (by simpa only [List.any_cons, neg_value hx, Bool.false_or] using h)

theorem sat_of_not_all {v : ℕ → Bool} {xs : List Sat.Literal}
    (h : ¬ xs.all (value v) = true) :
    (valuation v).satisfies (xs.map Sat.Literal.negate) := by
  induction xs with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    intro hx
    apply ih
    intro hxs
    apply h
    have hx' : value v x = true := by
      have u := neg_value_flip hx
      cases x <;> exact u
    exact Bool.and_eq_true_iff.mpr ⟨hx', hxs⟩

theorem gate_sound {G : Network} {v : ℕ → Bool} (hv : Valid G v)
    (cl : Sat.Clause) (h : gateTest G cl = true) : (valuation v).satisfies cl := by
  change List Sat.Literal at cl
  cases cl with
  | nil => exact (Bool.false_ne_true h).elim
  | cons x ys =>
    cases x with
    | pos i =>
      cases he : G.children i with
      | none => simp [gateTest, he] at h
      | some xs =>
        have ho : opposite xs ys = true := by simpa only [gateTest, he] using h
        intro hi
        rw [opposite_eq ho]
        exact sat_of_not_all (fun hall => hi ((hv.gate i xs he).trans hall))
    | neg i =>
      cases ys with
      | nil => exact (Bool.false_ne_true h).elim
      | cons y zs =>
        cases zs with
        | cons _ _ => exact (Bool.false_ne_true h).elim
        | nil =>
          cases he : G.children i with
          | none => simp [gateTest, he] at h
          | some xs =>
            have ho : xs.any (same y) = true := by simpa only [gateTest, he] using h
            obtain ⟨z,hz,eq⟩ := List.any_eq_true.mp ho
            have hy : y ∈ xs := (same_eq eq).symm ▸ hz
            intro hi hf
            have all : xs.all (value v) = true := (hv.gate i xs he).symm.trans hi
            have yt := List.all_eq_true.mp all y hy
            exact Bool.false_ne_true ((neg_value hf).symm.trans yt)

theorem sound {G : Network} {v : ℕ → Bool} (hv : Valid G v)
    (cl : Sat.Clause) (h : test G cl = true) : (valuation v).satisfies cl := by
  rcases Bool.or_eq_true_iff.mp (show (gateTest G cl || G.rule cl) = true from h) with hg | hr
  · exact gate_sound hv cl hg
  · exact hv.rule cl hr

theorem checkAll {G : Network} {v : ℕ → Bool} (hv : Valid G v)
    {f : Sat.Fmla} (h : f.all (test G) = true) : (valuation v).satisfies_fmla f :=
  ⟨fun cl hc => sound hv cl (List.all_eq_true.mp h cl hc)⟩

theorem impossible {G : Network} {v : ℕ → Bool} (hv : Valid G v)
    {f : Sat.Fmla} (h : f.all (test G) = true) (bad : f.proof []) : False :=
  bad (valuation v) (checkAll hv h)

end EfRank

namespace EfRank

/-- Unit requirements, implications between two signed literals, and order
transitivity. Each triangle uses the index sequence (xy, yz, xz). -/
def basicTest (units : List Sat.Literal)
    (impact : Sat.Literal → Sat.Literal → Bool)
    (triangle : ℕ → ℕ → ℕ → Bool) : Sat.Clause → Bool
  | [a] => units.any (same a)
  | [a,b] => impact a.negate b
  | [.neg i, .neg j, .pos k] => triangle i j k
  | [.pos i, .pos j, .neg k] => triangle i j k
  | _ => false

theorem basic_sound {v : ℕ → Bool} {units : List Sat.Literal}
    {impact : Sat.Literal → Sat.Literal → Bool} {triangle : ℕ → ℕ → ℕ → Bool}
    (hu : units.all (value v) = true)
    (hi : ∀ a b, impact a b = true → value v a = true → value v b = true)
    (ht : ∀ i j k, triangle i j k = true → ∀ b, v i = b → v j = b → v k = b)
    (cl : Sat.Clause) (h : basicTest units impact triangle cl = true) :
    (valuation v).satisfies cl := by
  unfold basicTest at h
  split at h
  · next a =>
      obtain ⟨z,hz,eq⟩ := List.any_eq_true.mp h
      have ha : a ∈ units := (same_eq eq).symm ▸ hz
      intro f
      exact Bool.false_ne_true ((neg_value f).symm.trans (List.all_eq_true.mp hu a ha))
  · next a b =>
      intro fa fb
      exact Bool.false_ne_true ((neg_value fb).symm.trans (hi a.negate b h (neg_value_flip fa)))
  · next i j k =>
      intro fi fj fk
      exact fk (ht i j k h true fi fj)
  · next i j k =>
      intro fi fj fk
      have ek := ht i j k h false (Bool.eq_false_iff.mpr fi) (Bool.eq_false_iff.mpr fj)
      exact Bool.false_ne_true (ek.symm.trans fk)
  · exact (Bool.false_ne_true h).elim

end EfRank

namespace EfRank

def idx : Sat.Literal → ℕ
  | .pos i => i
  | .neg i => i

/-- The low five bits of a variable number give its level. -/
def depth (i : ℕ) : ℕ := i % 32

def below (i : ℕ) (xs : List Sat.Literal) : Bool :=
  xs.all (fun x => decide (depth (idx x) < depth i))

/-- A gate can be cited only if all its inputs have lower level.
Other variables retain their given values. -/
def filtered (G : Network) : Network where
  children i :=
    match G.children i with
    | some xs => if below i xs then some xs else none
    | none => none
  rule := G.rule

theorem filtered_some {G : Network} {i : ℕ} {xs : List Sat.Literal} :
    (filtered G).children i = some xs ↔ G.children i = some xs ∧ below i xs = true := by
  cases he : G.children i with
  | none => simp [filtered, he]
  | some ys =>
    by_cases h : below i ys = true
    · simp only [filtered, he, h, if_true, Option.some.injEq]
      exact ⟨fun e => ⟨e, e ▸ h⟩, fun a => a.1⟩
    · simp only [filtered, he, h, Option.some.injEq]
      constructor
      · intro e
        cases e
      · rintro ⟨rfl,eq⟩
        exact (h eq).elim

def evaluate (G : Network) (seed : ℕ → Bool) (i : ℕ) : Bool :=
  match (filtered G).children i with
  | none => seed i
  | some xs =>
    xs.all (value (fun j => if _h : depth j < depth i then evaluate G seed j else false))
termination_by depth i
decreasing_by exact _h

theorem evaluate_primitive (G : Network) (seed : ℕ → Bool) (i : ℕ)
    (he : G.children i = none) : evaluate G seed i = seed i := by
  rw [evaluate]
  simp [filtered, he]

private theorem all_eq_of_mem {p q : Sat.Literal → Bool} {xs : List Sat.Literal}
    (h : ∀ x ∈ xs, p x = q x) : xs.all p = xs.all q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro a x hx
    rw [← h x hx]
    exact a x hx
  · intro a x hx
    rw [h x hx]
    exact a x hx

theorem evaluate_gate (G : Network) (seed : ℕ → Bool) (i : ℕ) (xs : List Sat.Literal)
    (he : (filtered G).children i = some xs) :
    evaluate G seed i = xs.all (value (evaluate G seed)) := by
  have ho := (filtered_some.mp he).2
  unfold below at ho
  rw [evaluate, he]
  apply all_eq_of_mem
  intro x hx
  have h := of_decide_eq_true (List.all_eq_true.mp ho x hx)
  cases x <;> simp only [idx] at h <;> simp only [value, dif_pos h]

theorem evaluate_node (G : Network) (seed : ℕ → Bool) (i : ℕ) (xs : List Sat.Literal)
    (he : G.children i = some xs) (ho : below i xs = true) :
    evaluate G seed i = xs.all (value (evaluate G seed)) :=
  evaluate_gate G seed i xs (filtered_some.mpr ⟨he, ho⟩)

theorem evaluate_valid (G : Network) (seed : ℕ → Bool)
    (hr : ∀ cl, G.rule cl = true → (valuation (evaluate G seed)).satisfies cl) :
    Valid (filtered G) (evaluate G seed) :=
  ⟨evaluate_gate G seed, hr⟩

end EfRank

namespace EfRank
open Sat
set_option maxHeartbeats 18000000
set_option maxRecDepth 120000

/-- Bundle x has slot x/16 and marker mask x%16. In a board B each slot
has a block of four bits. The first three markers use bits 0, 1, 2. -/
def spot (B s : ℕ) := 16*s + (B >>> (4*s)) % 16
def drops (x : ℕ) : List ℕ :=
  ([1,2,4,8].filter (fun k => (x &&& k) != 0)).map (fun k => x-k)
def slots : List ℕ := [0,1,2,3]
def people : List ℕ := [0,1,2]
def others (s : ℕ) := slots.filter (· != s)
def two (j : ℕ) : List ℕ := if j = 0 then [0,1] else if j = 1 then [0,2] else [1,2]
def arrangement (j : ℕ) : List ℕ :=
  [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]][j]?.getD []
def board (x y z : ℕ) := (1 <<< (4*x)) + (2 <<< (4*y)) + (4 <<< (4*z))
def rows : List ℕ :=
  slots.flatMap fun x => slots.flatMap fun y => slots.map fun z => board x y z

/-- A level and three arguments. Only the last argument can be a board. -/
def key (k a b c : ℕ) := k + 32*(a+4*(b+64*c))
def first (i : ℕ) := i / 32 % 4
def mid (i : ℕ) := i / 128 % 64
def last (i : ℕ) := i / 8192
def low (x : ℕ) := Literal.neg (key 0 0 x 0)
def prefers (i x y : ℕ) : Literal :=
  if x < y then .pos (key 1 i x y) else .neg (key 1 i y x)

/-- A negative literal for a conjunction gate means that some input fails.
Levels 2 through 5 give the failed comparison, the acceptable seat,
the assignment and the absence of a seating with the specified spare.
Levels 6 through 11 select the majority favorite or the unused slot.
Levels 12 through 14 test the majority loser among the low bases.
The final conjunction asserts a tag, at most two low bases, and an
attainable spare for each tag. -/
def childrenAt (k a b c : ℕ) : Option (List Literal) :=
  match k with
  | 2 => some (((b :: drops b).map fun x => prefers a x c) ++
      ((drops c).map fun y => prefers a b y))
  | 3 => some ((others b).map fun t => .neg (key 2 a (spot c b) (spot c t)))
  | 4 => some (people.map fun i =>
      .pos (key 3 i ((others a)[(arrangement b)[i]?.getD 0]?.getD 0) c))
  | 5 => some ([0,1,2,3,4,5].map fun j => .neg (key 4 a j c))
  | 6 => some ((others b).map fun t => prefers a (spot c t) (spot c b))
  | 7 => some ((two a).map fun i => .pos (key 6 i b c))
  | 8 => some (people.map fun j => .neg (key 7 j a c))
  | 9 => some (slots.map fun t => .pos (key 8 t 0 c))
  | 10 => some (.pos (key 9 0 0 c) :: people.map fun i => .neg (key 6 i a c))
  | 11 => some [.pos (key 8 a 0 c), .neg (key 10 a 0 c)]
  | 12 => some ((two c).map fun i => prefers i (16*a) (16*b))
  | 13 => some (low (16*b) :: people.map fun j => .neg (key 12 a b j))
  | 14 => some (low (16*a) :: (others a).map fun t => .neg (key 13 a t 0))
  | 15 => some (slots.map fun t => .neg (key 14 t 0 0))
  | 16 => some ((others a).map fun j => low (16*j))
  | 17 => some (.pos (key 14 a 0 0) :: rows.map fun B => .pos (key 5 a 0 B))
  | 18 => some (.neg (key 15 0 0 0) ::
      ((slots.map fun s => Literal.neg (key 16 s 0 0)) ++
       (slots.map fun s => .neg (key 17 s 0 0))))
  | _ => none

def children (i : ℕ) := childrenAt (depth i) (first i) (mid i) (last i)

/-- Transitivity for three distinct slots in increasing slot order.
The reverse order gives the other polarity. -/
def triangle (i j k : ℕ) : Bool :=
  let a := first i
  let x := mid i
  let y := last i
  let z := last j
  depth i == 1 && a < 3 && x / 16 < y / 16 && y / 16 < z / 16 && z < 64 &&
  j == key 1 a y z && k == key 1 a x z

def fullRow (B : ℕ) : Bool :=
  let a := spot B 0 % 16
  let b := spot B 1 % 16
  let c := spot B 2 % 16
  let d := spot B 3 % 16
  B < 65536 && (a ||| b ||| c ||| d) == 7 && a+b+c+d == 7

/-- Every mobile shortening has the same bit as the whole slot,
low on the spare and high on every occupied seat. -/
def impact (x y : Literal) : Bool :=
  let q := idx x
  let B := last q
  let s := first q
  let z := mid (idx y)
  let t := z / 16
  same x (.neg (key 5 s 0 B)) && fullRow B &&
  same y (if s == t then low z else (low z).negate) &&
  (spot B t :: drops (spot B t)).contains z

def rainbow (x y z : ℕ) : List Literal :=
  [.neg (key 11 0 0 0), .neg (key 11 1 0 (1 <<< (4*x))),
   .neg (key 11 2 0 ((1 <<< (4*x)) + (2 <<< (4*y)))), .neg (key 11 3 0 (board x y z))]

def inputs (x y z : ℕ) := rainbow x y z ++ [Literal.neg (key 18 0 0 0)]
def network (x y z : ℕ) : Network :=
  ⟨children, basicTest (inputs x y z) impact triangle⟩

/-- Evaluate the tag and all seating tests from the raw high bits and order bits. -/
def computeBits (seed : ℕ → Bool) := evaluate (network 0 0 0) seed

structure Model (v : ℕ → Bool) : Prop where
  order : ∀ i j k, triangle i j k = true → ∀ b, v i = b → v j = b → v k = b
  color : ∀ a b, impact a b = true → value v a = true → value v b = true

def PathCase (x y z : ℕ) : Prop :=
  ∀ seed, Model (computeBits seed) → (rainbow x y z).all (value (computeBits seed)) = true →
    computeBits seed (key 18 0 0 0) = true

theorem path_of_certificate (x y z : ℕ) {f : Sat.Fmla}
    (ok : f.all (test (filtered (network x y z))) = true) (bad : f.proof []) :
    PathCase x y z := by
  intro seed h hr
  by_contra hn
  refine impossible (v := computeBits seed) ?_ ok bad
  refine ⟨evaluate_gate (network 0 0 0) seed, basic_sound ?_ h.color h.order⟩
  simp [inputs,hr,value,Bool.eq_false_iff.mpr hn]
end EfRank



namespace EfRank
open Sat
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {α : Type} [LinearOrder α]

/-- Each score is indexed first by the observer, then by the bundle code.
The comparison bit for x < y says that y is strictly preferred to x. -/
def rawSeed (score : ℕ → ℕ → α) (high : ℕ → Bool) (k : ℕ) : Bool :=
  if depth k = 0 then high (mid k)
  else decide (score (first k) (mid k) < score (first k) (last k))

def StrictSlots (score : ℕ → ℕ → α) : Prop :=
  ∀ i < 3, ∀ x < 64, ∀ y < 64, x / 16 ≠ y / 16 → score i x ≠ score i y

theorem unpackKey {k a b : ℕ} (c : ℕ) (hk : k < 32) (ha : a < 4) (hb : b < 64) :
    depth (key k a b c) = k ∧ first (key k a b c) = a ∧
    mid (key k a b c) = b ∧ last (key k a b c) = c := by
  unfold depth first mid last key
  omega

theorem rawHigh (score : ℕ → ℕ → α) (high : ℕ → Bool) {x : ℕ} (hx : x < 64) :
    computeBits (rawSeed score high) (key 0 0 x 0) = high x := by
  obtain ⟨d,_,m,_⟩ := unpackKey 0 (by decide : 0 < 32) (by decide : 0 < 4) hx
  have noneHere : (network 0 0 0).children (key 0 0 x 0) = none := by
    change children (key 0 0 x 0) = none
    simp only [children,d,childrenAt]
  unfold computeBits
  rw [evaluate_primitive _ _ _ noneHere]
  simp only [rawSeed,d,m,if_true]

theorem rawLow (score : ℕ → ℕ → α) (high : ℕ → Bool) {x : ℕ} (hx : x < 64) :
    value (computeBits (rawSeed score high)) (low x) = !(high x) := by
  simp only [low,value,rawHigh score high hx]

theorem rawCompareAt (score : ℕ → ℕ → α) (high : ℕ → Bool) {i : ℕ} (d : depth i = 1) :
    computeBits (rawSeed score high) i =
      decide (score (first i) (mid i) < score (first i) (last i)) := by
  have noneHere : (network 0 0 0).children i = none := by
    change children i = none
    simp only [children,d,childrenAt]
  unfold computeBits
  rw [evaluate_primitive _ _ _ noneHere]
  simp [rawSeed,d]

theorem rawCompare (score : ℕ → ℕ → α) (high : ℕ → Bool) {a x : ℕ} (y : ℕ)
    (ha : a < 4) (hx : x < 64) :
    computeBits (rawSeed score high) (key 1 a x y) = decide (score a x < score a y) := by
  obtain ⟨d,f,m,l⟩ := unpackKey y (by decide : 1 < 32) ha hx
  rw [rawCompareAt score high d,f,m,l]

/-- Only the reversed encoding needs the hypothesis that different slots
have distinct scores. -/
theorem rawPrefers {score : ℕ → ℕ → α} (high : ℕ → Bool) (strict : StrictSlots score)
    {a x y : ℕ} (ha : a < 3) (hx : x < 64) (hy : y < 64) (ne : x / 16 ≠ y / 16) :
    value (computeBits (rawSeed score high)) (prefers a x y) = true ↔ score a x < score a y := by
  have ha' : a < 4 := by omega
  unfold prefers
  split
  · simp only [value,rawCompare score high y ha' hx,decide_eq_true_eq]
  simp only [value,rawCompare score high x ha' hy,Bool.not_eq_true',
    decide_eq_false_iff_not,not_lt]
  exact ⟨fun h => lt_of_le_of_ne h (strict a ha x hx y hy ne), fun h => h.le⟩

/-- Transitivity of the actual rankings supplies both polarities of every
triangle tested by the model. -/
theorem rawOrder (score : ℕ → ℕ → α) (high : ℕ → Bool) (i j k : ℕ)
    (h : triangle i j k = true) (b : Bool)
    (hi : computeBits (rawSeed score high) i = b)
    (hj : computeBits (rawSeed score high) j = b) :
    computeBits (rawSeed score high) k = b := by
  simp only [triangle,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨d,a⟩,xy⟩,yz⟩,z⟩,ej⟩,ek⟩ := h
  have ha : first i < 4 := by omega
  have hx : mid i < 64 := by omega
  have hy : last i < 64 := by omega
  rw [rawCompareAt score high d] at hi
  rw [ej,rawCompare score high (last j) ha hy] at hj
  rw [ek,rawCompare score high (last j) ha hx]
  cases b
  · simp only [decide_eq_false_iff_not,not_lt] at hi hj ⊢
    exact hj.trans hi
  simp only [decide_eq_true_eq] at hi hj ⊢
  exact hi.trans hj

/-- Whenever the encoded placement admits spare s, each of its shortenings
is low and every occupied shortening is high. -/
def PlacementColors (score : ℕ → ℕ → α) (high : ℕ → Bool) : Prop :=
  ∀ B, fullRow B = true → ∀ s < 4,
    computeBits (rawSeed score high) (key 5 s 0 B) = false →
    ∀ t < 4, ∀ z ∈ spot B t :: drops (spot B t), high z = !(s == t)

private theorem negativeTrue {v : ℕ → Bool} {x : ℕ}
    (h : value v (.neg x) = true) : v x = false := by
  simpa [value] using h

private theorem negativeFalse {v : ℕ → Bool} {x : ℕ}
    (h : value v (.neg x) = false) : v x = true := by
  simpa [value] using h

theorem rawModel (score : ℕ → ℕ → α) (high : ℕ → Bool)
    (hc : PlacementColors score high) : Model (computeBits (rawSeed score high)) := by
  refine ⟨rawOrder score high,?_⟩
  intro a b h ha
  simp only [impact,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨ea,hr⟩,eb⟩,mem⟩ := h
  let s := first (idx a)
  let z := mid (idx b)
  let B := last (idx a)
  have hs : s < 4 := Nat.mod_lt _ (by decide)
  have hz : z < 64 := Nat.mod_lt _ (by decide)
  have ht : z / 16 < 4 := by omega
  have lost : computeBits (rawSeed score high) (key 5 s 0 B) = false := by
    rw [same_eq ea] at ha
    exact negativeTrue ha
  have col := hc B hr s hs lost (z/16) ht z (by simpa only [List.contains_iff_mem] using mem)
  rw [same_eq eb]
  change value _ (if s == z / 16 then low z else (low z).negate) = true
  cases hst : (s == z / 16) <;>
    simp [low,Literal.negate,value,rawHigh score high hz,col,hst]

/-- All output gates can be read without unfolding the recursive evaluator. -/
theorem readGate (seed : ℕ → Bool) {k a b c : ℕ} {xs : List Literal}
    (hk : k < 32) (ha : a < 4) (hb : b < 64)
    (shape : childrenAt k a b c = some xs) (valid : below (key k a b c) xs = true) :
    computeBits seed (key k a b c) = xs.all (value (computeBits seed)) := by
  obtain ⟨d,f,m,l⟩ := unpackKey c hk ha hb
  refine evaluate_node (network 0 0 0) seed _ _ ?_ valid
  change children (key k a b c) = some xs
  unfold children
  rw [d,f,m,l]
  exact shape

private theorem read12 (seed : ℕ → Bool) {a b j : ℕ} (ha : a < 4) (hb : b < 4) (hj : j < 3) :
    computeBits seed (key 12 a b j) =
      ((two j).map fun i => prefers i (16*a) (16*b)).all (value (computeBits seed)) := by
  refine readGate seed (by decide) ha (by omega) rfl ?_
  have h : ∀ s t : Fin 4, ∀ r : Fin 3,
      below (key 12 s.val t.val r.val)
        ((two r.val).map fun i => prefers i (16*s.val) (16*t.val)) = true := by decide +kernel
  exact h ⟨a,ha⟩ ⟨b,hb⟩ ⟨j,hj⟩

private theorem read13 (seed : ℕ → Bool) {a b : ℕ} (ha : a < 4) (hb : b < 4) :
    computeBits seed (key 13 a b 0) =
      (low (16*b) :: people.map fun j => .neg (key 12 a b j)).all (value (computeBits seed)) := by
  refine readGate seed (by decide) ha (by omega) rfl ?_
  have h : ∀ s t : Fin 4, below (key 13 s.val t.val 0)
      (low (16*t.val) :: people.map fun j => .neg (key 12 s.val t.val j)) = true := by decide +kernel
  exact h ⟨a,ha⟩ ⟨b,hb⟩

private theorem read14 (seed : ℕ → Bool) {a : ℕ} (ha : a < 4) :
    computeBits seed (key 14 a 0 0) =
      (low (16*a) :: (others a).map fun t => .neg (key 13 a t 0)).all (value (computeBits seed)) := by
  refine readGate seed (by decide) ha (by decide) rfl ?_
  have h : ∀ s : Fin 4, below (key 14 s.val 0 0)
      (low (16*s.val) :: (others s.val).map fun t => .neg (key 13 s.val t 0)) = true := by decide +kernel
  exact h ⟨a,ha⟩

private theorem read15 (seed : ℕ → Bool) :
    computeBits seed (key 15 0 0 0) =
      (slots.map fun t => Literal.neg (key 14 t 0 0)).all (value (computeBits seed)) := by
  exact readGate seed (by decide) (by decide) (by decide) rfl (by decide +kernel)

private theorem read16 (seed : ℕ → Bool) {a : ℕ} (ha : a < 4) :
    computeBits seed (key 16 a 0 0) =
      ((others a).map fun j => low (16*j)).all (value (computeBits seed)) := by
  refine readGate seed (by decide) ha (by decide) rfl ?_
  have h : ∀ s : Fin 4, below (key 16 s.val 0 0)
      ((others s.val).map fun j => low (16*j)) = true := by decide +kernel
  exact h ⟨a,ha⟩

private theorem read17 (seed : ℕ → Bool) {a : ℕ} (ha : a < 4) :
    computeBits seed (key 17 a 0 0) =
      (.pos (key 14 a 0 0) :: rows.map fun B => Literal.pos (key 5 a 0 B)).all
        (value (computeBits seed)) := by
  refine readGate seed (by decide) ha (by decide) rfl ?_
  have h : ∀ s : Fin 4, below (key 17 s.val 0 0)
      (.pos (key 14 s.val 0 0) :: rows.map fun B => Literal.pos (key 5 s.val 0 B)) = true := by
    decide +kernel
  exact h ⟨a,ha⟩

private theorem read18 (seed : ℕ → Bool) :
    computeBits seed (key 18 0 0 0) =
      (.neg (key 15 0 0 0) ::
        ((slots.map fun s => Literal.neg (key 16 s 0 0)) ++
         (slots.map fun s => Literal.neg (key 17 s 0 0)))).all (value (computeBits seed)) := by
  exact readGate seed (by decide) (by decide) (by decide) rfl (by decide +kernel)

private theorem slotBound {s : ℕ} : s ∈ slots ↔ s < 4 := by
  simp [slots]
  omega

private theorem otherSlot {s t : ℕ} : t ∈ others s ↔ t < 4 ∧ t ≠ s := by
  simp [others,slotBound]

private theorem agentBound {i : ℕ} : i ∈ people ↔ i < 3 := by
  simp [people]
  omega

private theorem falseChild {xs : List ℕ} {v : ℕ → Bool} {f : ℕ → Literal}
    (h : (xs.map f).all (value v) = false) : ∃ i ∈ xs, value v (f i) = false := by
  obtain ⟨a,ha,not_a⟩ := List.all_eq_false.mp h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact ⟨i,hi,Bool.eq_false_iff.mpr not_a⟩

private theorem trueChild {xs : List ℕ} {v : ℕ → Bool} {f : ℕ → Literal}
    (h : (xs.map f).all (value v) = true) {i : ℕ} (hi : i ∈ xs) :
    value v (f i) = true :=
  List.all_eq_true.mp h _ (List.mem_map_of_mem hi)

private theorem twoDistinct {r : ℕ} (hr : r < 3) :
    ∃ i j : ℕ, i < 3 ∧ j < 3 ∧ i ≠ j ∧ i ∈ two r ∧ j ∈ two r := by
  have h : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases h with rfl|rfl|rfl
  · exact ⟨0,1,by decide⟩
  · exact ⟨0,2,by decide⟩
  exact ⟨1,2,by decide⟩

/-- The spare label depends only on the fixed cores. At most one other
core is low, and any such core is preferred by a strict majority. -/
structure ThreeMarkerTag (score : ℕ → ℕ → α) (high : ℕ → Bool) (s : ℕ) : Prop where
  slot : s < 4
  isLow : high (16*s) = false
  onlyTwo : ∃ t < 4, ∀ u < 4, high (16*u) = false → u = s ∨ u = t
  loses : ∀ t < 4, t ≠ s → high (16*t) = false →
    ∃ i j : ℕ, i < 3 ∧ j < 3 ∧ i ≠ j ∧
      score i (16*s) < score i (16*t) ∧ score j (16*s) < score j (16*t)
  witness : ∃ x y z : ℕ, x < 4 ∧ y < 4 ∧ z < 4 ∧
    computeBits (rawSeed score high) (key 5 s 0 (board x y z)) = false

theorem ThreeMarkerTag.unique {score : ℕ → ℕ → α} {high : ℕ → Bool} {s t : ℕ}
    (a : ThreeMarkerTag score high s) (b : ThreeMarkerTag score high t) : s = t := by
  by_contra ne
  obtain ⟨i,j,hi,hj,ij,pi,pj⟩ := a.loses t b.slot (Ne.symm ne) b.isLow
  obtain ⟨k,l,hk,hl,kl,pk,pl⟩ := b.loses s a.slot ne a.isLow
  have meet : i = k ∨ i = l ∨ j = k ∨ j = l := by omega
  rcases meet with rfl|rfl|rfl|rfl
  · exact lt_asymm pi pk
  · exact lt_asymm pi pl
  · exact lt_asymm pj pk
  exact lt_asymm pj pl

private theorem twoLowOfExclusions (high : ℕ → Bool) {s : ℕ} (hs : s < 4)
    (lo : high (16*s) = false)
    (excl : ∀ c < 4, ∃ j < 4, j ≠ c ∧ high (16*j) = true) :
    ∃ t < 4, ∀ u < 4, high (16*u) = false → u = s ∨ u = t := by
  by_cases yes : ∃ t < 4, t ≠ s ∧ high (16*t) = false
  · obtain ⟨t,ht,ne,lt⟩ := yes
    refine ⟨t,ht,?_⟩
    intro u hu lu
    by_contra bad
    have us : u ≠ s := fun e => bad (.inl e)
    have ut : u ≠ t := fun e => bad (.inr e)
    have spare : ∀ a b d : Fin 4, a ≠ b → d ≠ a → d ≠ b →
        ∃ c : Fin 4, ∀ j : Fin 4, j ≠ c → j = a ∨ j = b ∨ j = d := by decide +kernel
    obtain ⟨c,hc⟩ := spare ⟨s,hs⟩ ⟨t,ht⟩ ⟨u,hu⟩
      (fun e => ne (congrArg Fin.val e.symm))
      (fun e => us (congrArg Fin.val e))
      (fun e => ut (congrArg Fin.val e))
    obtain ⟨j,hj,nj,hi⟩ := excl c.val c.isLt
    have h : j = s ∨ j = t ∨ j = u := by
      simpa only [Fin.ext_iff] using hc ⟨j,hj⟩ (fun e => nj (congrArg Fin.val e))
    rcases h with e|e|e
    · simp [e,lo] at hi
    · simp [e,lt] at hi
    simp [e,lu] at hi
  refine ⟨s,hs,fun u hu lu => Or.inl ?_⟩
  by_contra ne
  exact yes ⟨u,hu,ne,lu⟩

theorem semanticTagOfGate {score : ℕ → ℕ → α} {high : ℕ → Bool}
    (strict : StrictSlots score)
    (gate : computeBits (rawSeed score high) (key 18 0 0 0) = true) :
    ∃ s, ThreeMarkerTag score high s := by
  let seed := rawSeed score high
  rw [read18, List.all_cons,List.all_append,Bool.and_eq_true_iff,Bool.and_eq_true_iff] at gate
  obtain ⟨g15,g16,g17⟩ := gate
  have h15 := negativeTrue g15
  rw [read15] at h15
  obtain ⟨s,hs,yes⟩ := falseChild h15
  have bs := slotBound.mp hs
  have tag := negativeFalse yes
  have h14 := tag
  rw [read14 _ bs,List.all_cons,Bool.and_eq_true_iff] at h14
  have lowS : high (16*s) = false := by
    have e := h14.1
    rw [rawLow score high (by omega : 16*s < 64)] at e
    simpa using e
  refine ⟨s,bs,lowS,?_,?_,?_⟩
  · apply twoLowOfExclusions high bs lowS
    intro c bc
    have h16 := negativeTrue (trueChild g16 (slotBound.mpr bc))
    rw [read16 _ bc] at h16
    obtain ⟨j,hj,lj⟩ := falseChild h16
    obtain ⟨bj,nj⟩ := otherSlot.mp hj
    rw [rawLow score high (by omega : 16*j < 64)] at lj
    exact ⟨j,bj,nj,by simpa using lj⟩
  · intro t bt ne lowT
    have h13 := negativeTrue (trueChild h14.2 (otherSlot.mpr ⟨bt,ne⟩))
    rw [read13 _ bs bt,List.all_cons,rawLow score high (by omega : 16*t < 64),lowT] at h13
    have missing : (people.map fun j => Literal.neg (key 12 s t j)).all
        (value (computeBits seed)) = false := by simpa using h13
    obtain ⟨r,hr,found⟩ := falseChild missing
    have br := agentBound.mp hr
    have h12 := negativeFalse found
    rw [read12 _ bs bt br] at h12
    obtain ⟨i,j,hi,hj,ij,pi,pj⟩ := twoDistinct br
    have hit (k : ℕ) (bk : k < 3) (pk : k ∈ two r) : score k (16*s) < score k (16*t) := by
      apply (rawPrefers high strict bk (by omega : 16*s < 64) (by omega : 16*t < 64)
        (by omega)).mp
      exact trueChild h12 pk
    exact ⟨i,j,hi,hj,ij,hit i hi pi,hit j hj pj⟩
  have h17 := negativeTrue (trueChild g17 hs)
  rw [read17 _ bs,List.all_cons,value,tag,Bool.true_and] at h17
  obtain ⟨B,hB,placed⟩ := falseChild h17
  simp only [rows,List.mem_flatMap,List.mem_map] at hB
  obtain ⟨x,hx,y,hy,z,hz,rfl⟩ := hB
  exact ⟨x,y,z,slotBound.mp hx,slotBound.mp hy,slotBound.mp hz,placed⟩

theorem semanticTagOfPath {score : ℕ → ℕ → α} {high : ℕ → Bool} {x y z : ℕ}
    (path : PathCase x y z) (strict : StrictSlots score) (hc : PlacementColors score high)
    (flag : (rainbow x y z).all (value (computeBits (rawSeed score high))) = true) :
    ∃ s, ThreeMarkerTag score high s :=
  semanticTagOfGate strict (path _ (rawModel score high hc) flag)

end EfRank

namespace EfRank
open Sat
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

variable {α : Type} [LinearOrder α]

def LosesTo (u : ℕ → α) (x y : ℕ) : Prop :=
  (∀ z ∈ x :: drops x, u z < u y) ∧ ∀ z ∈ drops y, u x < u z

def TopSlot (u : ℕ → α) (s B : ℕ) : Prop :=
  ∀ t ∈ others s, u (spot B t) < u (spot B s)

def Defeated (u : ℕ → ℕ → α) (s B : ℕ) : Prop :=
  ¬ ∃ j ∈ people, ∀ i ∈ two j, TopSlot (u i) s B

def LowerVote (u : ℕ → ℕ → α) (s B : ℕ) : Prop :=
  ¬ Defeated u s B ∨ ((∀ t ∈ slots, Defeated u t B) ∧
    ∀ i ∈ people, ¬ TopSlot (u i) s B)

def owner (s j i : ℕ) := ((others s)[(arrangement j)[i]?.getD 0]?.getD 0)

def Leaves (u : ℕ → ℕ → α) (s B : ℕ) : Prop :=
  ∃ j ∈ [0,1,2,3,4,5], ∀ i ∈ people, ∀ t ∈ others (owner s j i),
    ¬ LosesTo (u i) (spot B (owner s j i)) (spot B t)

def SeatColors (u : ℕ → ℕ → α) (high : ℕ → Bool) : Prop :=
  ∀ B, fullRow B = true → ∀ s < 4, Leaves u s B →
    ∀ t < 4, ∀ z ∈ spot B t :: drops (spot B t), high z = !(s == t)

def FourVotes (u : ℕ → ℕ → α) (x y z : ℕ) : Prop :=
  LowerVote u 0 0 ∧ LowerVote u 1 (1 <<< (4*x)) ∧
    LowerVote u 2 ((1 <<< (4*x)) + (2 <<< (4*y))) ∧ LowerVote u 3 (board x y z)

structure Tag (u : ℕ → ℕ → α) (high : ℕ → Bool) (s : ℕ) : Prop where
  slot : s < 4
  isLow : high (16*s) = false
  onlyTwo : ∃ t < 4, ∀ a < 4, high (16*a) = false → a = s ∨ a = t
  loses : ∀ t < 4, t ≠ s → high (16*t) = false →
    ∃ i j : ℕ, i < 3 ∧ j < 3 ∧ i ≠ j ∧
      u i (16*s) < u i (16*t) ∧ u j (16*s) < u j (16*t)
  witness : ∃ x y z : ℕ, x < 4 ∧ y < 4 ∧ z < 4 ∧ Leaves u s (board x y z)

def TagCheck (α : Type) [LinearOrder α] := ∀ (u : ℕ → ℕ → α) (high : ℕ → Bool),
  StrictSlots u → SeatColors u high → ∀ x y z : Fin 4,
    FourVotes u x y z → ∃ s, Tag u high s

theorem key_depth {k : ℕ} (hk : k < 32) (a b c : ℕ) : depth (key k a b c) = k := by
  unfold depth key
  omega

lemma pref_depth (i x y : ℕ) : depth (idx (prefers i x y)) = 1 := by
  unfold prefers
  split <;> exact key_depth (by decide) _ _ _

lemma less_all {k a b c : ℕ} {xs : List Literal} (hk : k < 32)
    (h : ∀ l ∈ xs, depth (idx l) < k) : below (key k a b c) xs = true := by
  simp only [below,List.all_eq_true,decide_eq_true_eq,key_depth hk]
  exact h

lemma cut_preserves {x y : ℕ} (hx : x < 64) (e : y ∈ x :: drops x) :
    y < 64 ∧ y/16 = x/16 := by
  have small : ∀ k : Fin 64, ((k.val :: drops k.val).all fun z =>
      decide (z < 64 ∧ z/16 = k.val/16)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (small ⟨x,hx⟩) y e)

lemma spot_spec (B : ℕ) {s : ℕ} (hs : s < 4) : spot B s < 64 ∧ spot B s / 16 = s := by
  unfold spot
  omega

lemma slot_lt {s : ℕ} (h : s ∈ slots) : s < 4 := by
  simp [slots] at h
  omega

lemma distinctSlot {s t : ℕ} (h : t ∈ others s) : t < 4 ∧ s ≠ t := by
  exact ⟨slot_lt (List.mem_filter.mp h).1, Ne.symm (bne_iff_ne.mp (List.mem_filter.mp h).2)⟩

lemma person_lt {i : ℕ} (hi : i ∈ people) : i < 3 := by
  simp [people] at hi
  omega

variable {u : ℕ → ℕ → α} (bits : ℕ → Bool) (strict : StrictSlots u)
local notation "v" => computeBits (rawSeed u bits)

include strict in
lemma loss_iff (B : ℕ) {i s t : ℕ} (hi : i < 3) (hs : s < 4) (ht : t ∈ others s) :
    v (key 2 i (spot B s) (spot B t)) = true ↔ LosesTo (u i) (spot B s) (spot B t) := by
  obtain ⟨h,ne⟩ := distinctSlot ht
  obtain ⟨hx,ex⟩ := spot_spec B hs
  obtain ⟨hy,ey⟩ := spot_spec B h
  let x := spot B s
  let y := spot B t
  have read : v (key 2 i x y) = (((x :: drops x).map fun z => prefers i z y) ++
      ((drops y).map fun z => prefers i x z)).all (value v) := by
    refine readGate _ (by decide) (by omega) hx rfl (less_all (by decide) ?_)
    intro l hl
    rcases List.mem_append.mp hl with hl|hl <;> obtain ⟨z,_,rfl⟩ := List.mem_map.mp hl <;>
      rw [pref_depth] <;> decide
  rw [read,List.all_append,Bool.and_eq_true_iff,List.all_map,List.all_map]
  simp only [List.all_eq_true,Function.comp_apply,LosesTo]
  apply and_congr
  · apply forall_congr'
    intro z
    apply forall_congr'
    intro he
    obtain ⟨hz,ez⟩ := cut_preserves hx he
    exact rawPrefers bits strict hi hz hy (by rwa [ez,ex,ey])
  apply forall_congr'
  intro z
  apply forall_congr'
  intro he
  obtain ⟨hz,ez⟩ := cut_preserves hy (List.mem_cons_of_mem _ he)
  exact rawPrefers bits strict hi hx hz (by rwa [ez,ex,ey])

lemma readNeg {f : ℕ → ℕ} {xs : List ℕ} {w : ℕ → Bool} :
    ((xs.map fun i => Literal.neg (f i)).all (value w) = true) ↔
      ∀ i ∈ xs, ¬ w (f i) = true := by
  simp only [List.all_map,List.all_eq_true,Function.comp_apply,value,Bool.not_eq_true',
    Bool.eq_false_iff]

lemma readPos {f : ℕ → ℕ} {xs : List ℕ} {w : ℕ → Bool} :
    ((xs.map fun i => Literal.pos (f i)).all (value w) = true) ↔
      ∀ i ∈ xs, w (f i) = true := by
  simp only [List.all_map,List.all_eq_true,Function.comp_apply,value]

lemma owner_lt {s j i : ℕ} (hs : s < 4) (hj : j ∈ [0,1,2,3,4,5]) (hi : i < 3) :
    owner s j i < 4 := by
  have b : ∀ x : Fin 4, ∀ y : Fin 6, ∀ z : Fin 3, owner x y z < 4 := by decide +kernel
  exact b ⟨s,hs⟩ ⟨j,by simp at hj; omega⟩ ⟨i,hi⟩

include strict in
lemma take_iff (B : ℕ) {i s : ℕ} (hi : i < 3) (hs : s < 4) :
    v (key 3 i s B) = true ↔
    ∀ t ∈ others s, ¬ LosesTo (u i) (spot B s) (spot B t) := by
  have read : v (key 3 i s B) =
      ((others s).map fun t => Literal.neg (key 2 i (spot B s) (spot B t))).all (value v) := by
    refine readGate _ (by decide) (by omega) (by omega) rfl (less_all (by decide) ?_)
    intro l hl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
    simp only [idx,key_depth (by decide : 2 < 32)]
    decide
  rw [read,readNeg]
  exact forall_congr' fun t => forall_congr' fun ht => not_congr (loss_iff bits strict B hi hs ht)

include strict in
lemma assignment_iff (B : ℕ) {s j : ℕ} (hs : s < 4) (hj : j ∈ [0,1,2,3,4,5]) :
    v (key 4 s j B) = true ↔
    ∀ i ∈ people, ∀ t ∈ others (owner s j i),
      ¬ LosesTo (u i) (spot B (owner s j i)) (spot B t) := by
  have read : v (key 4 s j B) =
      (people.map fun i => Literal.pos (key 3 i (owner s j i) B)).all (value v) := by
    refine readGate _ (by decide) hs (by simp at hj; omega) rfl (less_all (by decide) ?_)
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    simp only [idx,key_depth (by decide : 3 < 32)]
    decide
  rw [read,readPos]
  exact forall_congr' fun i => forall_congr' fun hi =>
    take_iff bits strict B (person_lt hi) (owner_lt hs hj (person_lt hi))

include strict in
lemma leaves_iff (B : ℕ) {s : ℕ} (hs : s < 4) :
    v (key 5 s 0 B) = false ↔ Leaves u s B := by
  have read : v (key 5 s 0 B) =
      ([0,1,2,3,4,5].map fun j => Literal.neg (key 4 s j B)).all (value v) := by
    refine readGate _ (by decide) hs (by decide) rfl (less_all (by decide) ?_)
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    simp only [idx,key_depth (by decide : 4 < 32)]
    decide
  rw [read,List.all_eq_false]
  constructor
  · rintro ⟨l,hl,b⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
    exact ⟨j,hj,(assignment_iff bits strict B hs hj).mp (by simpa [value] using b)⟩
  rintro ⟨j,hj,h⟩
  exact ⟨_,List.mem_map.mpr ⟨j,hj,rfl⟩,by simp [value,(assignment_iff bits strict B hs hj).mpr h]⟩

include strict in
lemma best_iff (B : ℕ) {i s : ℕ} (hi : i < 3) (hs : s < 4) :
    v (key 6 i s B) = true ↔ TopSlot (u i) s B := by
  have read : v (key 6 i s B) =
      ((others s).map fun t => prefers i (spot B t) (spot B s)).all (value v) := by
    refine readGate _ (by decide) (by omega) (by omega) rfl (less_all (by decide) ?_)
    intro l hl
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hl
    rw [pref_depth]
    decide
  rw [read,List.all_map,List.all_eq_true]
  unfold TopSlot
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  obtain ⟨b,ne⟩ := distinctSlot ht
  obtain ⟨hx,ex⟩ := spot_spec B hs
  obtain ⟨hy,ey⟩ := spot_spec B b
  exact rawPrefers bits strict hi hy hx (by rw [ey,ex]; exact ne.symm)

include strict in
lemma pair_iff (B : ℕ) {j s : ℕ} (hj : j ∈ people) (hs : s < 4) :
    v (key 7 j s B) = true ↔ ∀ i ∈ two j, TopSlot (u i) s B := by
  have hj' := person_lt hj
  have read : v (key 7 j s B) =
      ((two j).map fun i => Literal.pos (key 6 i s B)).all (value v) := by
    refine readGate _ (by decide) (by omega) (by omega) rfl (less_all (by decide) ?_)
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    simp only [idx,key_depth (by decide : 6 < 32)]
    decide
  rw [read,readPos]
  refine forall_congr' fun i => forall_congr' fun hi => best_iff bits strict B ?_ hs
  simp only [two] at hi
  split at hi <;> [skip; split at hi] <;> simp at hi <;> omega

include strict in
lemma defeated_iff (B : ℕ) {s : ℕ} (hs : s < 4) :
    v (key 8 s 0 B) = true ↔ Defeated u s B := by
  have read : v (key 8 s 0 B) =
      (people.map fun j => Literal.neg (key 7 j s B)).all (value v) := by
    refine readGate _ (by decide) hs (by decide) rfl (less_all (by decide) ?_)
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    simp only [idx,key_depth (by decide : 7 < 32)]
    decide
  rw [read,readNeg]
  simp only [Defeated,not_exists,not_and]
  exact forall_congr' fun j => forall_congr' fun hj => not_congr (pair_iff bits strict B hj hs)

include strict in
lemma miss_iff (B : ℕ) {s : ℕ} (hs : s < 4) :
    v (key 10 s 0 B) = true ↔
      (∀ t ∈ slots, Defeated u t B) ∧ ∀ i ∈ people, ¬ TopSlot (u i) s B := by
  have read9 : v (key 9 0 0 B) =
      (slots.map fun t => Literal.pos (key 8 t 0 B)).all (value v) := by
    refine readGate _ (by decide) (by decide) (by decide) rfl (less_all (by decide) ?_)
    intro l hl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    simp only [idx,key_depth (by decide : 8 < 32)]
    decide
  have read : v (key 10 s 0 B) =
      (Literal.pos (key 9 0 0 B) :: people.map fun i => Literal.neg (key 6 i s B)).all (value v) := by
    refine readGate _ (by decide) hs (by decide) rfl (less_all (by decide) ?_)
    intro l hl
    rcases List.mem_cons.mp hl with rfl|h
    · simp only [idx,key_depth (by decide : 9 < 32)]; decide
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp only [idx,key_depth (by decide : 6 < 32)]
    decide
  rw [read,List.all_cons,Bool.and_eq_true_iff,value,read9,readPos,readNeg]
  exact and_congr (forall_congr' fun t => forall_congr' fun ht =>
    defeated_iff bits strict B (slot_lt ht)) (forall_congr' fun i => forall_congr' fun hi =>
      not_congr (best_iff bits strict B (person_lt hi) hs))

include strict in
lemma vote_iff (B : ℕ) {s : ℕ} (hs : s < 4) :
    value v (.neg (key 11 s 0 B)) = true ↔ LowerVote u s B := by
  have read : v (key 11 s 0 B) =
      [Literal.pos (key 8 s 0 B), Literal.neg (key 10 s 0 B)].all (value v) := by
    refine readGate _ (by decide) hs (by decide) rfl (less_all (by decide) ?_)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro l (rfl|rfl)
    · simp only [idx,key_depth (by decide : 8 < 32)]; decide
    simp only [idx,key_depth (by decide : 10 < 32)]; decide
  simp only [value,read,List.all_cons,List.all_nil,Bool.and_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,Bool.and_eq_true_iff,defeated_iff bits strict B hs,miss_iff bits strict B hs,
    LowerVote]
  constructor
  · intro h
    by_cases a : Defeated u s B
    · exact Or.inr (Classical.byContradiction fun b => h ⟨a,b⟩)
    exact Or.inl a
  rintro (h | h) ⟨a,b⟩
  · exact h a
  exact b h

include strict in
lemma votes_flag {x y z : ℕ} (h : FourVotes u x y z) :
    (rainbow x y z).all (value v) = true := by
  simp only [rainbow,List.all_cons,List.all_nil,Bool.and_eq_true_iff]
  exact ⟨(vote_iff bits strict _ (by decide : 0 < 4)).mpr h.1,
    (vote_iff bits strict _ (by decide : 1 < 4)).mpr h.2.1,
    (vote_iff bits strict _ (by decide : 2 < 4)).mpr h.2.2.1,
    (vote_iff bits strict _ (by decide : 3 < 4)).mpr h.2.2.2,trivial⟩

theorem tag_of_paths (paths : ∀ x y z : Fin 4, PathCase x y z) : TagCheck α := by
  intro score high hs hc x y z flag
  have color : PlacementColors score high := by
    intro B hB s h seated
    exact hc B hB s h ((leaves_iff high hs B h).mp seated)
  obtain ⟨s,t⟩ := semanticTagOfPath (paths x y z) hs color (votes_flag high hs flag)
  obtain ⟨a,b,c,ha,hb,hc',arr⟩ := t.witness
  exact ⟨s,t.slot,t.isLow,t.onlyTwo,t.loses,a,b,c,ha,hb,hc',
    (leaves_iff high hs _ t.slot).mp arr⟩

end EfRank

theorem ef1_four_three_marker_tag_of_paths {α : Type} [LinearOrder α]
    (paths : ∀ x y z : Fin 4, EfRank.PathCase x y z) : EfRank.TagCheck α := EfRank.tag_of_paths paths
