import AFTD.Prelude
import AFTD.Kb.Tcs.TreeLeafPeelingRankOrbitObstruction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# two_hub_complete_peeling_word_collision

Topic: graphs   Node: d29ec460b448

Provenance: helper lemma. Auxiliary reconstruction argument for the fixed-core conjecture in arXiv:2612.02091v1, Section 4.

Join a hub with four singleton arms and one length-two arm to a hub with two singleton arms and two length-two arms. The hubs are unmarked. The first coloring marks two singleton arms at the first hub and one entire length-two arm at the second. The second coloring marks the entire length-two arm at the first hub and both singleton arms at the second. Only the first has a marked length-two arm at a degree-five hub. Nevertheless for every finite Boolean word the two trees have exactly the same number of ways to delete one leaf at a time until empty while reading that chronological color word. The recurrence counts each available tip, admits a hub only at degree at most one, and counts both ends of any residual nonsingleton monochrome path.
-/

namespace DoubleHubPeel

/-- At one unmarked hub, count unmarked singleton arms, marked singletons,
unmarked length-two arms, and marked length-two arms, respectively.
Every vertex on an arm has that arm's color. -/
structure Arms where
  whiteOne : ℕ
  blackOne : ℕ
  whiteTwo : ℕ
  blackTwo : ℕ
deriving DecidableEq,Repr,Inhabited

def Arms.size (s : Arms) := s.whiteOne + s.blackOne + 2*(s.whiteTwo + s.blackTwo)
def Arms.degree (s : Arms) := s.whiteOne + s.blackOne + s.whiteTwo + s.blackTwo
def Arms.key (s : Arms) :=
  Nat.pair s.whiteOne (Nat.pair s.blackOne (Nat.pair s.whiteTwo s.blackTwo))

inductive Shape where
  | pair (left right : Arms)
  | spider (arms : Arms)
  | path (black : Bool) (vertices : ℕ)
  | empty
deriving DecidableEq,Repr,Inhabited

def two (a b : Arms) : Shape := if a.key ≤ b.key then .pair a b else .pair b a
def line (c : Bool) (n : ℕ) : Shape := if n=0 then .empty else .path c n

abbrev Move := Bool × Shape × ℕ

def armMoves (s : Arms) (f : Arms → Shape) : List Move :=
  [(false,f {s with whiteOne := s.whiteOne-1},s.whiteOne),
   (true,f {s with blackOne := s.blackOne-1},s.blackOne),
   (false,f {s with whiteTwo := s.whiteTwo-1,whiteOne := s.whiteOne+1},s.whiteTwo),
   (true,f {s with blackTwo := s.blackTwo-1,blackOne := s.blackOne+1},s.blackTwo)]

/-- Remove a tip of any arm or a hub of current degree at most one.
After the last hub of a spider is removed, its possible remaining arm is monochrome. -/
def moves : Shape → List Move
  | .pair a b =>
    armMoves a (two · b) ++ armMoves b (two a ·) ++
      (if a.degree = 0 then [(false,.spider b,1)] else []) ++
      (if b.degree = 0 then [(false,.spider a,1)] else [])
  | .spider a =>
    armMoves a .spider ++ (if a.degree ≤ 1 then
      [(false,line (0 < a.blackOne+a.blackTwo) a.size,1)] else [])
  | .path c n => if n=0 then [] else [(c,line c (n-1),if n=1 then 1 else 2)]
  | .empty => []

def count : List Bool → Shape → ℤ
  | [], s => if s = .empty then 1 else 0
  | b::w, s => ((moves s).map fun (c,t,k) => if c=b then (k:ℤ)*count w t else 0).sum

abbrev Row := List (Shape × ℤ)
def eval (r : Row) (w : List Bool) : ℤ := (r.map fun (s,k) => k*count w s).sum

def scaledMoves (b : Bool) (t : Shape × ℤ) : Row :=
  ((moves t.1).filter fun z => z.1 == b && z.2.2 != 0).map
    fun z => (z.2.1,t.2*z.2.2)

def step (b : Bool) (r : Row) : Row := r.flatMap (scaledMoves b)

theorem eval_append (a b : Row) (w) : eval (a++b) w = eval a w + eval b w := by
  simp [eval]

theorem eval_scaledMoves (b : Bool) (s : Shape) (k : ℤ) (w : List Bool) :
    eval (scaledMoves b (s,k)) w = k * count (b::w) s := by
  unfold eval scaledMoves
  simp only [count, List.map_map,Function.comp_def]
  generalize moves s = L
  induction L with
  | nil => simp
  | cons z L ih =>
    obtain ⟨c,t,m⟩ := z
    by_cases h : c=b <;> by_cases hz : m=0 <;>
      simp [h,hz,List.filter_cons,mul_add,mul_assoc] at ih ⊢ <;> rw [ih]

theorem eval_step (b : Bool) (r : Row) (w : List Bool) :
    eval r (b::w) = eval (step b r) w := by
  induction r with
  | nil => simp [eval,step]
  | cons z r ih =>
    obtain ⟨s,k⟩ := z
    change k * count (b::w) s + eval r (b::w) = eval (scaledMoves b (s,k) ++ step b r) w
    rw [eval_append,eval_scaledMoves,ih]

def insertWeight (s : Shape) (k : ℤ) : Row → Row
  | [] => if k=0 then [] else [(s,k)]
  | (t,v)::rest => if s=t then (if k+v=0 then rest else (t,k+v)::rest)
    else (t,v)::insertWeight s k rest

def gather (r : Row) := r.foldr (fun z acc => insertWeight z.1 z.2 acc) []

theorem eval_insertWeight (s : Shape) (k : ℤ) (r : Row) (w : List Bool) :
    eval (insertWeight s k r) w = k * count w s + eval r w := by
  induction r with
  | nil =>
    by_cases hk : k=0 <;> simp [insertWeight,eval,hk]
  | cons z r ih =>
    obtain ⟨t,v⟩ := z
    by_cases h : s=t
    · subst s
      by_cases hz : k+v=0
      · have hk : k = -v := by omega
        simp [insertWeight,hz,eval,hk]
      · simp [insertWeight,hz,eval,add_mul,add_assoc]
    · simp only [insertWeight,if_neg h]
      change v*count w t+eval (insertWeight s k r) w = k*count w s+(v*count w t+eval r w)
      rw [ih]; ring

theorem eval_gather (r : Row) (w) : eval (gather r) w = eval r w := by
  induction r with
  | nil => rfl
  | cons z r ih =>
    change eval (insertWeight z.1 z.2 (gather r)) w = _
    rw [eval_insertWeight,ih]
    rfl

def scale (k : ℤ) (r : Row) : Row := r.map fun z => (z.1,k*z.2)
theorem eval_scale (k : ℤ) (r : Row) (w) : eval (scale k r) w = k * eval r w := by
  induction r with
  | nil => simp [scale,eval]
  | cons z r ih =>
    change k*z.2*count w z.1 + eval (scale k r) w = k*(z.2*count w z.1+eval r w)
    rw [ih]; ring

def rowMatch (r t : Row) (k : ℤ) : Bool := (gather (r ++ scale (-k) t)).isEmpty

theorem eval_of_rowMatch {r t : Row} {k : ℤ} (h : rowMatch r t k) (w) :
    eval r w = k * eval t w := by
  have he : gather (r ++ scale (-k) t) = [] := List.isEmpty_iff.mp h
  have hh := eval_gather (r ++ scale (-k) t) w
  rw [he,eval_append,eval_scale] at hh
  change 0 = _ at hh
  linarith

theorem zero_from_children {r s t : Row} {j k : ℤ}
    (hempty : eval r [] = 0) (h0 : rowMatch (step false r) s j)
    (h1 : rowMatch (step true r) t k) (hs : ∀ w, eval s w = 0) (ht : ∀ w, eval t w = 0) :
    ∀ w, eval r w = 0 := by
  intro w
  cases w with
  | nil => exact hempty
  | cons b w =>
    cases b
    · rw [eval_step,eval_of_rowMatch h0,hs,mul_zero]
    · rw [eval_step,eval_of_rowMatch h1,ht,mul_zero]

end DoubleHubPeel

namespace DoubleHubPeel

def treeState0 : Shape := two ⟨0,0,0,0⟩ ⟨0,0,1,1⟩

def treeState1 : Shape := two ⟨0,0,0,0⟩ ⟨0,0,2,0⟩

def treeState2 : Shape := two ⟨0,0,0,0⟩ ⟨0,1,2,0⟩

def treeState3 : Shape := two ⟨0,0,0,0⟩ ⟨0,2,1,0⟩

def treeState4 : Shape := two ⟨0,0,0,0⟩ ⟨0,2,2,0⟩

def treeState5 : Shape := two ⟨0,0,0,0⟩ ⟨1,0,1,1⟩

def treeState6 : Shape := two ⟨0,0,0,0⟩ ⟨1,2,1,0⟩

def treeState7 : Shape := two ⟨0,0,0,0⟩ ⟨2,0,0,1⟩

def treeState8 : Shape := two ⟨0,0,0,0⟩ ⟨2,0,1,0⟩

def treeState9 : Shape := two ⟨0,0,0,0⟩ ⟨2,0,1,1⟩

def treeState10 : Shape := two ⟨0,0,0,0⟩ ⟨2,1,1,0⟩

def treeState11 : Shape := two ⟨0,0,0,0⟩ ⟨2,2,0,0⟩

def treeState12 : Shape := two ⟨0,0,0,0⟩ ⟨2,2,1,0⟩

def treeState13 : Shape := two ⟨0,0,0,0⟩ ⟨3,0,0,1⟩

def treeState14 : Shape := two ⟨0,0,0,0⟩ ⟨3,2,0,0⟩

def treeState15 : Shape := two ⟨0,0,0,0⟩ ⟨4,0,0,0⟩

def treeState16 : Shape := two ⟨0,0,0,0⟩ ⟨4,0,0,1⟩

def treeState17 : Shape := two ⟨0,0,0,0⟩ ⟨4,1,0,0⟩

def treeState18 : Shape := two ⟨0,0,0,1⟩ ⟨0,0,1,0⟩

def treeState19 : Shape := two ⟨0,0,0,1⟩ ⟨0,0,2,0⟩

def treeState20 : Shape := two ⟨0,0,0,1⟩ ⟨0,1,1,0⟩

def treeState21 : Shape := two ⟨0,0,0,1⟩ ⟨0,1,2,0⟩

def treeState22 : Shape := two ⟨0,0,0,1⟩ ⟨0,2,1,0⟩

def treeState23 : Shape := two ⟨0,0,0,1⟩ ⟨0,2,2,0⟩

def treeState24 : Shape := two ⟨0,0,0,1⟩ ⟨1,0,1,0⟩

def treeState25 : Shape := two ⟨0,0,0,1⟩ ⟨1,1,1,0⟩

def treeState26 : Shape := two ⟨0,0,0,1⟩ ⟨1,2,1,0⟩

def treeState27 : Shape := two ⟨0,0,0,1⟩ ⟨2,0,0,0⟩

def treeState28 : Shape := two ⟨0,0,0,1⟩ ⟨2,0,1,0⟩

def treeState29 : Shape := two ⟨0,0,0,1⟩ ⟨2,1,0,0⟩

def treeState30 : Shape := two ⟨0,0,0,1⟩ ⟨2,1,1,0⟩

def treeState31 : Shape := two ⟨0,0,0,1⟩ ⟨2,2,0,0⟩

def treeState32 : Shape := two ⟨0,0,0,1⟩ ⟨2,2,1,0⟩

def treeState33 : Shape := two ⟨0,0,0,1⟩ ⟨3,0,0,0⟩

def treeState34 : Shape := two ⟨0,0,0,1⟩ ⟨3,1,0,0⟩

def treeState35 : Shape := two ⟨0,0,0,1⟩ ⟨3,2,0,0⟩

def treeState36 : Shape := two ⟨0,0,1,0⟩ ⟨0,0,1,0⟩

def treeState37 : Shape := two ⟨0,0,1,0⟩ ⟨0,0,1,1⟩

def treeState38 : Shape := two ⟨0,0,1,0⟩ ⟨0,1,1,0⟩

def treeState39 : Shape := two ⟨0,0,1,0⟩ ⟨0,2,0,0⟩

def treeState40 : Shape := two ⟨0,0,1,0⟩ ⟨0,2,1,0⟩

def treeState41 : Shape := two ⟨0,0,1,0⟩ ⟨1,0,0,1⟩

def treeState42 : Shape := two ⟨0,0,1,0⟩ ⟨1,0,1,0⟩

def treeState43 : Shape := two ⟨0,0,1,0⟩ ⟨1,0,1,1⟩

def treeState44 : Shape := two ⟨0,0,1,0⟩ ⟨1,1,1,0⟩

def treeState45 : Shape := two ⟨0,0,1,0⟩ ⟨1,2,0,0⟩

def treeState46 : Shape := two ⟨0,0,1,0⟩ ⟨1,2,1,0⟩

def treeState47 : Shape := two ⟨0,0,1,0⟩ ⟨2,0,0,0⟩

def treeState48 : Shape := two ⟨0,0,1,0⟩ ⟨2,0,0,1⟩

def treeState49 : Shape := two ⟨0,0,1,0⟩ ⟨2,0,1,0⟩

def treeState50 : Shape := two ⟨0,0,1,0⟩ ⟨2,0,1,1⟩

def treeState51 : Shape := two ⟨0,0,1,0⟩ ⟨2,1,0,0⟩

def treeState52 : Shape := two ⟨0,0,1,0⟩ ⟨2,1,1,0⟩

def treeState53 : Shape := two ⟨0,0,1,0⟩ ⟨2,2,0,0⟩

def treeState54 : Shape := two ⟨0,0,1,0⟩ ⟨2,2,1,0⟩

def treeState55 : Shape := two ⟨0,0,1,0⟩ ⟨3,0,0,0⟩

def treeState56 : Shape := two ⟨0,0,1,0⟩ ⟨3,0,0,1⟩

def treeState57 : Shape := two ⟨0,0,1,0⟩ ⟨3,1,0,0⟩

def treeState58 : Shape := two ⟨0,0,1,0⟩ ⟨3,2,0,0⟩

def treeState59 : Shape := two ⟨0,0,1,0⟩ ⟨4,0,0,0⟩

def treeState60 : Shape := two ⟨0,0,1,0⟩ ⟨4,0,0,1⟩

def treeState61 : Shape := two ⟨0,0,1,0⟩ ⟨4,1,0,0⟩

def treeState62 : Shape := two ⟨0,0,1,1⟩ ⟨0,1,0,0⟩

def treeState63 : Shape := two ⟨0,0,1,1⟩ ⟨0,1,1,0⟩

def treeState64 : Shape := two ⟨0,0,1,1⟩ ⟨0,2,0,0⟩

def treeState65 : Shape := two ⟨0,0,1,1⟩ ⟨0,2,1,0⟩

def treeState66 : Shape := two ⟨0,0,1,1⟩ ⟨1,0,0,0⟩

def treeState67 : Shape := two ⟨0,0,1,1⟩ ⟨1,0,1,0⟩

def treeState68 : Shape := two ⟨0,0,1,1⟩ ⟨1,1,0,0⟩

def treeState69 : Shape := two ⟨0,0,1,1⟩ ⟨1,1,1,0⟩

def treeState70 : Shape := two ⟨0,0,1,1⟩ ⟨1,2,0,0⟩

def treeState71 : Shape := two ⟨0,0,1,1⟩ ⟨1,2,1,0⟩

def treeState72 : Shape := two ⟨0,0,1,1⟩ ⟨2,0,0,0⟩

def treeState73 : Shape := two ⟨0,0,1,1⟩ ⟨2,0,1,0⟩

def treeState74 : Shape := two ⟨0,0,1,1⟩ ⟨2,1,0,0⟩

def treeState75 : Shape := two ⟨0,0,1,1⟩ ⟨2,1,1,0⟩

def treeState76 : Shape := two ⟨0,0,1,1⟩ ⟨2,2,0,0⟩

def treeState77 : Shape := two ⟨0,0,1,1⟩ ⟨2,2,1,0⟩

def treeState78 : Shape := two ⟨0,0,1,1⟩ ⟨3,0,0,0⟩

def treeState79 : Shape := two ⟨0,0,1,1⟩ ⟨3,1,0,0⟩

def treeState80 : Shape := two ⟨0,0,1,1⟩ ⟨3,2,0,0⟩

def treeState81 : Shape := two ⟨0,0,2,0⟩ ⟨0,1,0,0⟩

def treeState82 : Shape := two ⟨0,0,2,0⟩ ⟨1,0,0,0⟩

def treeState83 : Shape := two ⟨0,0,2,0⟩ ⟨1,0,0,1⟩

def treeState84 : Shape := two ⟨0,0,2,0⟩ ⟨1,1,0,0⟩

def treeState85 : Shape := two ⟨0,0,2,0⟩ ⟨2,0,0,0⟩

def treeState86 : Shape := two ⟨0,0,2,0⟩ ⟨2,0,0,1⟩

def treeState87 : Shape := two ⟨0,0,2,0⟩ ⟨2,1,0,0⟩

def treeState88 : Shape := two ⟨0,0,2,0⟩ ⟨3,0,0,0⟩

def treeState89 : Shape := two ⟨0,0,2,0⟩ ⟨3,0,0,1⟩

def treeState90 : Shape := two ⟨0,0,2,0⟩ ⟨3,1,0,0⟩

def treeState91 : Shape := two ⟨0,0,2,0⟩ ⟨4,0,0,0⟩

def treeState92 : Shape := two ⟨0,0,2,0⟩ ⟨4,0,0,1⟩

def treeState93 : Shape := two ⟨0,0,2,0⟩ ⟨4,1,0,0⟩

def treeState94 : Shape := two ⟨0,1,0,0⟩ ⟨0,1,2,0⟩

def treeState95 : Shape := two ⟨0,1,0,0⟩ ⟨0,2,1,0⟩

def treeState96 : Shape := two ⟨0,1,0,0⟩ ⟨0,2,2,0⟩

def treeState97 : Shape := two ⟨0,1,0,0⟩ ⟨1,0,1,1⟩

def treeState98 : Shape := two ⟨0,1,0,0⟩ ⟨1,2,1,0⟩

def treeState99 : Shape := two ⟨0,1,0,0⟩ ⟨2,0,0,1⟩

def treeState100 : Shape := two ⟨0,1,0,0⟩ ⟨2,0,1,0⟩

def treeState101 : Shape := two ⟨0,1,0,0⟩ ⟨2,0,1,1⟩

def treeState102 : Shape := two ⟨0,1,0,0⟩ ⟨2,1,1,0⟩

def treeState103 : Shape := two ⟨0,1,0,0⟩ ⟨2,2,0,0⟩

def treeState104 : Shape := two ⟨0,1,0,0⟩ ⟨2,2,1,0⟩

def treeState105 : Shape := two ⟨0,1,0,0⟩ ⟨3,0,0,1⟩

def treeState106 : Shape := two ⟨0,1,0,0⟩ ⟨3,2,0,0⟩

def treeState107 : Shape := two ⟨0,1,0,0⟩ ⟨4,0,0,0⟩

def treeState108 : Shape := two ⟨0,1,0,0⟩ ⟨4,0,0,1⟩

def treeState109 : Shape := two ⟨0,1,0,0⟩ ⟨4,1,0,0⟩

def treeState110 : Shape := two ⟨0,1,1,0⟩ ⟨0,1,1,0⟩

def treeState111 : Shape := two ⟨0,1,1,0⟩ ⟨0,2,0,0⟩

def treeState112 : Shape := two ⟨0,1,1,0⟩ ⟨0,2,1,0⟩

def treeState113 : Shape := two ⟨0,1,1,0⟩ ⟨1,0,0,1⟩

def treeState114 : Shape := two ⟨0,1,1,0⟩ ⟨1,0,1,0⟩

def treeState115 : Shape := two ⟨0,1,1,0⟩ ⟨1,0,1,1⟩

def treeState116 : Shape := two ⟨0,1,1,0⟩ ⟨1,1,1,0⟩

def treeState117 : Shape := two ⟨0,1,1,0⟩ ⟨1,2,0,0⟩

def treeState118 : Shape := two ⟨0,1,1,0⟩ ⟨1,2,1,0⟩

def treeState119 : Shape := two ⟨0,1,1,0⟩ ⟨2,0,0,0⟩

def treeState120 : Shape := two ⟨0,1,1,0⟩ ⟨2,0,0,1⟩

def treeState121 : Shape := two ⟨0,1,1,0⟩ ⟨2,0,1,0⟩

def treeState122 : Shape := two ⟨0,1,1,0⟩ ⟨2,0,1,1⟩

def treeState123 : Shape := two ⟨0,1,1,0⟩ ⟨2,1,0,0⟩

def treeState124 : Shape := two ⟨0,1,1,0⟩ ⟨2,1,1,0⟩

def treeState125 : Shape := two ⟨0,1,1,0⟩ ⟨2,2,0,0⟩

def treeState126 : Shape := two ⟨0,1,1,0⟩ ⟨2,2,1,0⟩

def treeState127 : Shape := two ⟨0,1,1,0⟩ ⟨3,0,0,0⟩

def treeState128 : Shape := two ⟨0,1,1,0⟩ ⟨3,0,0,1⟩

def treeState129 : Shape := two ⟨0,1,1,0⟩ ⟨3,1,0,0⟩

def treeState130 : Shape := two ⟨0,1,1,0⟩ ⟨3,2,0,0⟩

def treeState131 : Shape := two ⟨0,1,1,0⟩ ⟨4,0,0,0⟩

def treeState132 : Shape := two ⟨0,1,1,0⟩ ⟨4,0,0,1⟩

def treeState133 : Shape := two ⟨0,1,1,0⟩ ⟨4,1,0,0⟩

def treeState134 : Shape := two ⟨0,1,2,0⟩ ⟨1,0,0,0⟩

def treeState135 : Shape := two ⟨0,1,2,0⟩ ⟨1,0,0,1⟩

def treeState136 : Shape := two ⟨0,1,2,0⟩ ⟨1,1,0,0⟩

def treeState137 : Shape := two ⟨0,1,2,0⟩ ⟨2,0,0,0⟩

def treeState138 : Shape := two ⟨0,1,2,0⟩ ⟨2,0,0,1⟩

def treeState139 : Shape := two ⟨0,1,2,0⟩ ⟨2,1,0,0⟩

def treeState140 : Shape := two ⟨0,1,2,0⟩ ⟨3,0,0,0⟩

def treeState141 : Shape := two ⟨0,1,2,0⟩ ⟨3,0,0,1⟩

def treeState142 : Shape := two ⟨0,1,2,0⟩ ⟨3,1,0,0⟩

def treeState143 : Shape := two ⟨0,1,2,0⟩ ⟨4,0,0,0⟩

def treeState144 : Shape := two ⟨0,1,2,0⟩ ⟨4,0,0,1⟩

def treeState145 : Shape := two ⟨0,1,2,0⟩ ⟨4,1,0,0⟩

def treeState146 : Shape := two ⟨0,2,0,0⟩ ⟨1,0,1,0⟩

def treeState147 : Shape := two ⟨0,2,0,0⟩ ⟨1,0,1,1⟩

def treeState148 : Shape := two ⟨0,2,0,0⟩ ⟨1,1,1,0⟩

def treeState149 : Shape := two ⟨0,2,0,0⟩ ⟨2,0,0,0⟩

def treeState150 : Shape := two ⟨0,2,0,0⟩ ⟨2,0,0,1⟩

def treeState151 : Shape := two ⟨0,2,0,0⟩ ⟨2,0,1,0⟩

def treeState152 : Shape := two ⟨0,2,0,0⟩ ⟨2,0,1,1⟩

def treeState153 : Shape := two ⟨0,2,0,0⟩ ⟨2,1,0,0⟩

def treeState154 : Shape := two ⟨0,2,0,0⟩ ⟨2,1,1,0⟩

def treeState155 : Shape := two ⟨0,2,0,0⟩ ⟨3,0,0,0⟩

def treeState156 : Shape := two ⟨0,2,0,0⟩ ⟨3,0,0,1⟩

def treeState157 : Shape := two ⟨0,2,0,0⟩ ⟨3,1,0,0⟩

def treeState158 : Shape := two ⟨0,2,0,0⟩ ⟨4,0,0,0⟩

def treeState159 : Shape := two ⟨0,2,0,0⟩ ⟨4,0,0,1⟩

def treeState160 : Shape := two ⟨0,2,0,0⟩ ⟨4,1,0,0⟩

def treeState161 : Shape := two ⟨0,2,1,0⟩ ⟨1,0,0,0⟩

def treeState162 : Shape := two ⟨0,2,1,0⟩ ⟨1,0,0,1⟩

def treeState163 : Shape := two ⟨0,2,1,0⟩ ⟨1,0,1,0⟩

def treeState164 : Shape := two ⟨0,2,1,0⟩ ⟨1,0,1,1⟩

def treeState165 : Shape := two ⟨0,2,1,0⟩ ⟨1,1,0,0⟩

def treeState166 : Shape := two ⟨0,2,1,0⟩ ⟨1,1,1,0⟩

def treeState167 : Shape := two ⟨0,2,1,0⟩ ⟨2,0,0,0⟩

def treeState168 : Shape := two ⟨0,2,1,0⟩ ⟨2,0,0,1⟩

def treeState169 : Shape := two ⟨0,2,1,0⟩ ⟨2,0,1,0⟩

def treeState170 : Shape := two ⟨0,2,1,0⟩ ⟨2,0,1,1⟩

def treeState171 : Shape := two ⟨0,2,1,0⟩ ⟨2,1,0,0⟩

def treeState172 : Shape := two ⟨0,2,1,0⟩ ⟨2,1,1,0⟩

def treeState173 : Shape := two ⟨0,2,1,0⟩ ⟨3,0,0,0⟩

def treeState174 : Shape := two ⟨0,2,1,0⟩ ⟨3,0,0,1⟩

def treeState175 : Shape := two ⟨0,2,1,0⟩ ⟨3,1,0,0⟩

def treeState176 : Shape := two ⟨0,2,1,0⟩ ⟨4,0,0,0⟩

def treeState177 : Shape := two ⟨0,2,1,0⟩ ⟨4,0,0,1⟩

def treeState178 : Shape := two ⟨0,2,1,0⟩ ⟨4,1,0,0⟩

def treeState179 : Shape := two ⟨0,2,2,0⟩ ⟨1,0,0,0⟩

def treeState180 : Shape := two ⟨0,2,2,0⟩ ⟨1,0,0,1⟩

def treeState181 : Shape := two ⟨0,2,2,0⟩ ⟨1,1,0,0⟩

def treeState182 : Shape := two ⟨0,2,2,0⟩ ⟨2,0,0,0⟩

def treeState183 : Shape := two ⟨0,2,2,0⟩ ⟨2,0,0,1⟩

def treeState184 : Shape := two ⟨0,2,2,0⟩ ⟨2,1,0,0⟩

def treeState185 : Shape := two ⟨0,2,2,0⟩ ⟨3,0,0,0⟩

def treeState186 : Shape := two ⟨0,2,2,0⟩ ⟨3,0,0,1⟩

def treeState187 : Shape := two ⟨0,2,2,0⟩ ⟨3,1,0,0⟩

def treeState188 : Shape := two ⟨0,2,2,0⟩ ⟨4,0,0,0⟩

def treeState189 : Shape := two ⟨0,2,2,0⟩ ⟨4,0,0,1⟩

def treeState190 : Shape := two ⟨0,2,2,0⟩ ⟨4,1,0,0⟩

def treeState191 : Shape := two ⟨1,0,0,0⟩ ⟨1,0,1,1⟩

def treeState192 : Shape := two ⟨1,0,0,0⟩ ⟨1,2,1,0⟩

def treeState193 : Shape := two ⟨1,0,0,0⟩ ⟨2,0,0,1⟩

def treeState194 : Shape := two ⟨1,0,0,0⟩ ⟨2,0,1,0⟩

def treeState195 : Shape := two ⟨1,0,0,0⟩ ⟨2,0,1,1⟩

def treeState196 : Shape := two ⟨1,0,0,0⟩ ⟨2,1,1,0⟩

def treeState197 : Shape := two ⟨1,0,0,0⟩ ⟨2,2,0,0⟩

def treeState198 : Shape := two ⟨1,0,0,0⟩ ⟨2,2,1,0⟩

def treeState199 : Shape := two ⟨1,0,0,0⟩ ⟨3,0,0,1⟩

def treeState200 : Shape := two ⟨1,0,0,0⟩ ⟨3,2,0,0⟩

def treeState201 : Shape := two ⟨1,0,0,0⟩ ⟨4,0,0,0⟩

def treeState202 : Shape := two ⟨1,0,0,0⟩ ⟨4,0,0,1⟩

def treeState203 : Shape := two ⟨1,0,0,0⟩ ⟨4,1,0,0⟩

def treeState204 : Shape := two ⟨1,0,0,1⟩ ⟨1,0,1,0⟩

def treeState205 : Shape := two ⟨1,0,0,1⟩ ⟨1,1,1,0⟩

def treeState206 : Shape := two ⟨1,0,0,1⟩ ⟨1,2,1,0⟩

def treeState207 : Shape := two ⟨1,0,0,1⟩ ⟨2,0,0,0⟩

def treeState208 : Shape := two ⟨1,0,0,1⟩ ⟨2,0,1,0⟩

def treeState209 : Shape := two ⟨1,0,0,1⟩ ⟨2,1,0,0⟩

def treeState210 : Shape := two ⟨1,0,0,1⟩ ⟨2,1,1,0⟩

def treeState211 : Shape := two ⟨1,0,0,1⟩ ⟨2,2,0,0⟩

def treeState212 : Shape := two ⟨1,0,0,1⟩ ⟨2,2,1,0⟩

def treeState213 : Shape := two ⟨1,0,0,1⟩ ⟨3,0,0,0⟩

def treeState214 : Shape := two ⟨1,0,0,1⟩ ⟨3,1,0,0⟩

def treeState215 : Shape := two ⟨1,0,0,1⟩ ⟨3,2,0,0⟩

def treeState216 : Shape := two ⟨1,0,1,0⟩ ⟨1,0,1,0⟩

def treeState217 : Shape := two ⟨1,0,1,0⟩ ⟨1,0,1,1⟩

def treeState218 : Shape := two ⟨1,0,1,0⟩ ⟨1,1,1,0⟩

def treeState219 : Shape := two ⟨1,0,1,0⟩ ⟨1,2,0,0⟩

def treeState220 : Shape := two ⟨1,0,1,0⟩ ⟨1,2,1,0⟩

def treeState221 : Shape := two ⟨1,0,1,0⟩ ⟨2,0,0,0⟩

def treeState222 : Shape := two ⟨1,0,1,0⟩ ⟨2,0,0,1⟩

def treeState223 : Shape := two ⟨1,0,1,0⟩ ⟨2,0,1,0⟩

def treeState224 : Shape := two ⟨1,0,1,0⟩ ⟨2,0,1,1⟩

def treeState225 : Shape := two ⟨1,0,1,0⟩ ⟨2,1,0,0⟩

def treeState226 : Shape := two ⟨1,0,1,0⟩ ⟨2,1,1,0⟩

def treeState227 : Shape := two ⟨1,0,1,0⟩ ⟨2,2,0,0⟩

def treeState228 : Shape := two ⟨1,0,1,0⟩ ⟨2,2,1,0⟩

def treeState229 : Shape := two ⟨1,0,1,0⟩ ⟨3,0,0,0⟩

def treeState230 : Shape := two ⟨1,0,1,0⟩ ⟨3,0,0,1⟩

def treeState231 : Shape := two ⟨1,0,1,0⟩ ⟨3,1,0,0⟩

def treeState232 : Shape := two ⟨1,0,1,0⟩ ⟨3,2,0,0⟩

def treeState233 : Shape := two ⟨1,0,1,0⟩ ⟨4,0,0,0⟩

def treeState234 : Shape := two ⟨1,0,1,0⟩ ⟨4,0,0,1⟩

def treeState235 : Shape := two ⟨1,0,1,0⟩ ⟨4,1,0,0⟩

def treeState236 : Shape := two ⟨1,0,1,1⟩ ⟨1,1,0,0⟩

def treeState237 : Shape := two ⟨1,0,1,1⟩ ⟨1,1,1,0⟩

def treeState238 : Shape := two ⟨1,0,1,1⟩ ⟨1,2,0,0⟩

def treeState239 : Shape := two ⟨1,0,1,1⟩ ⟨1,2,1,0⟩

def treeState240 : Shape := two ⟨1,0,1,1⟩ ⟨2,0,0,0⟩

def treeState241 : Shape := two ⟨1,0,1,1⟩ ⟨2,0,1,0⟩

def treeState242 : Shape := two ⟨1,0,1,1⟩ ⟨2,1,0,0⟩

def treeState243 : Shape := two ⟨1,0,1,1⟩ ⟨2,1,1,0⟩

def treeState244 : Shape := two ⟨1,0,1,1⟩ ⟨2,2,0,0⟩

def treeState245 : Shape := two ⟨1,0,1,1⟩ ⟨2,2,1,0⟩

def treeState246 : Shape := two ⟨1,0,1,1⟩ ⟨3,0,0,0⟩

def treeState247 : Shape := two ⟨1,0,1,1⟩ ⟨3,1,0,0⟩

def treeState248 : Shape := two ⟨1,0,1,1⟩ ⟨3,2,0,0⟩

def treeState249 : Shape := two ⟨1,1,0,0⟩ ⟨1,2,1,0⟩

def treeState250 : Shape := two ⟨1,1,0,0⟩ ⟨2,0,0,1⟩

def treeState251 : Shape := two ⟨1,1,0,0⟩ ⟨2,0,1,0⟩

def treeState252 : Shape := two ⟨1,1,0,0⟩ ⟨2,0,1,1⟩

def treeState253 : Shape := two ⟨1,1,0,0⟩ ⟨2,1,1,0⟩

def treeState254 : Shape := two ⟨1,1,0,0⟩ ⟨2,2,0,0⟩

def treeState255 : Shape := two ⟨1,1,0,0⟩ ⟨2,2,1,0⟩

def treeState256 : Shape := two ⟨1,1,0,0⟩ ⟨3,0,0,1⟩

def treeState257 : Shape := two ⟨1,1,0,0⟩ ⟨3,2,0,0⟩

def treeState258 : Shape := two ⟨1,1,0,0⟩ ⟨4,0,0,0⟩

def treeState259 : Shape := two ⟨1,1,0,0⟩ ⟨4,0,0,1⟩

def treeState260 : Shape := two ⟨1,1,0,0⟩ ⟨4,1,0,0⟩

def treeState261 : Shape := two ⟨1,1,1,0⟩ ⟨1,1,1,0⟩

def treeState262 : Shape := two ⟨1,1,1,0⟩ ⟨1,2,0,0⟩

def treeState263 : Shape := two ⟨1,1,1,0⟩ ⟨1,2,1,0⟩

def treeState264 : Shape := two ⟨1,1,1,0⟩ ⟨2,0,0,0⟩

def treeState265 : Shape := two ⟨1,1,1,0⟩ ⟨2,0,0,1⟩

def treeState266 : Shape := two ⟨1,1,1,0⟩ ⟨2,0,1,0⟩

def treeState267 : Shape := two ⟨1,1,1,0⟩ ⟨2,0,1,1⟩

def treeState268 : Shape := two ⟨1,1,1,0⟩ ⟨2,1,0,0⟩

def treeState269 : Shape := two ⟨1,1,1,0⟩ ⟨2,1,1,0⟩

def treeState270 : Shape := two ⟨1,1,1,0⟩ ⟨2,2,0,0⟩

def treeState271 : Shape := two ⟨1,1,1,0⟩ ⟨2,2,1,0⟩

def treeState272 : Shape := two ⟨1,1,1,0⟩ ⟨3,0,0,0⟩

def treeState273 : Shape := two ⟨1,1,1,0⟩ ⟨3,0,0,1⟩

def treeState274 : Shape := two ⟨1,1,1,0⟩ ⟨3,1,0,0⟩

def treeState275 : Shape := two ⟨1,1,1,0⟩ ⟨3,2,0,0⟩

def treeState276 : Shape := two ⟨1,1,1,0⟩ ⟨4,0,0,0⟩

def treeState277 : Shape := two ⟨1,1,1,0⟩ ⟨4,0,0,1⟩

def treeState278 : Shape := two ⟨1,1,1,0⟩ ⟨4,1,0,0⟩

def treeState279 : Shape := two ⟨1,2,0,0⟩ ⟨2,0,0,0⟩

def treeState280 : Shape := two ⟨1,2,0,0⟩ ⟨2,0,0,1⟩

def treeState281 : Shape := two ⟨1,2,0,0⟩ ⟨2,0,1,0⟩

def treeState282 : Shape := two ⟨1,2,0,0⟩ ⟨2,0,1,1⟩

def treeState283 : Shape := two ⟨1,2,0,0⟩ ⟨2,1,0,0⟩

def treeState284 : Shape := two ⟨1,2,0,0⟩ ⟨2,1,1,0⟩

def treeState285 : Shape := two ⟨1,2,0,0⟩ ⟨3,0,0,0⟩

def treeState286 : Shape := two ⟨1,2,0,0⟩ ⟨3,0,0,1⟩

def treeState287 : Shape := two ⟨1,2,0,0⟩ ⟨3,1,0,0⟩

def treeState288 : Shape := two ⟨1,2,0,0⟩ ⟨4,0,0,0⟩

def treeState289 : Shape := two ⟨1,2,0,0⟩ ⟨4,0,0,1⟩

def treeState290 : Shape := two ⟨1,2,0,0⟩ ⟨4,1,0,0⟩

def treeState291 : Shape := two ⟨1,2,1,0⟩ ⟨2,0,0,0⟩

def treeState292 : Shape := two ⟨1,2,1,0⟩ ⟨2,0,0,1⟩

def treeState293 : Shape := two ⟨1,2,1,0⟩ ⟨2,0,1,0⟩

def treeState294 : Shape := two ⟨1,2,1,0⟩ ⟨2,0,1,1⟩

def treeState295 : Shape := two ⟨1,2,1,0⟩ ⟨2,1,0,0⟩

def treeState296 : Shape := two ⟨1,2,1,0⟩ ⟨2,1,1,0⟩

def treeState297 : Shape := two ⟨1,2,1,0⟩ ⟨3,0,0,0⟩

def treeState298 : Shape := two ⟨1,2,1,0⟩ ⟨3,0,0,1⟩

def treeState299 : Shape := two ⟨1,2,1,0⟩ ⟨3,1,0,0⟩

def treeState300 : Shape := two ⟨1,2,1,0⟩ ⟨4,0,0,0⟩

def treeState301 : Shape := two ⟨1,2,1,0⟩ ⟨4,0,0,1⟩

def treeState302 : Shape := two ⟨1,2,1,0⟩ ⟨4,1,0,0⟩

def treeState303 : Shape := two ⟨2,0,0,0⟩ ⟨2,0,0,0⟩

def treeState304 : Shape := two ⟨2,0,0,0⟩ ⟨2,0,0,1⟩

def treeState305 : Shape := two ⟨2,0,0,0⟩ ⟨2,0,1,0⟩

def treeState306 : Shape := two ⟨2,0,0,0⟩ ⟨2,0,1,1⟩

def treeState307 : Shape := two ⟨2,0,0,0⟩ ⟨2,1,0,0⟩

def treeState308 : Shape := two ⟨2,0,0,0⟩ ⟨2,1,1,0⟩

def treeState309 : Shape := two ⟨2,0,0,0⟩ ⟨2,2,0,0⟩

def treeState310 : Shape := two ⟨2,0,0,0⟩ ⟨2,2,1,0⟩

def treeState311 : Shape := two ⟨2,0,0,0⟩ ⟨3,0,0,0⟩

def treeState312 : Shape := two ⟨2,0,0,0⟩ ⟨3,0,0,1⟩

def treeState313 : Shape := two ⟨2,0,0,0⟩ ⟨3,1,0,0⟩

def treeState314 : Shape := two ⟨2,0,0,0⟩ ⟨3,2,0,0⟩

def treeState315 : Shape := two ⟨2,0,0,0⟩ ⟨4,0,0,0⟩

def treeState316 : Shape := two ⟨2,0,0,0⟩ ⟨4,0,0,1⟩

def treeState317 : Shape := two ⟨2,0,0,0⟩ ⟨4,1,0,0⟩

def treeState318 : Shape := two ⟨2,0,0,1⟩ ⟨2,0,1,0⟩

def treeState319 : Shape := two ⟨2,0,0,1⟩ ⟨2,1,0,0⟩

def treeState320 : Shape := two ⟨2,0,0,1⟩ ⟨2,1,1,0⟩

def treeState321 : Shape := two ⟨2,0,0,1⟩ ⟨2,2,0,0⟩

def treeState322 : Shape := two ⟨2,0,0,1⟩ ⟨2,2,1,0⟩

def treeState323 : Shape := two ⟨2,0,0,1⟩ ⟨3,0,0,0⟩

def treeState324 : Shape := two ⟨2,0,0,1⟩ ⟨3,1,0,0⟩

def treeState325 : Shape := two ⟨2,0,0,1⟩ ⟨3,2,0,0⟩

def treeState326 : Shape := two ⟨2,0,1,0⟩ ⟨2,0,1,0⟩

def treeState327 : Shape := two ⟨2,0,1,0⟩ ⟨2,0,1,1⟩

def treeState328 : Shape := two ⟨2,0,1,0⟩ ⟨2,1,0,0⟩

def treeState329 : Shape := two ⟨2,0,1,0⟩ ⟨2,1,1,0⟩

def treeState330 : Shape := two ⟨2,0,1,0⟩ ⟨2,2,0,0⟩

def treeState331 : Shape := two ⟨2,0,1,0⟩ ⟨2,2,1,0⟩

def treeState332 : Shape := two ⟨2,0,1,0⟩ ⟨3,0,0,0⟩

def treeState333 : Shape := two ⟨2,0,1,0⟩ ⟨3,0,0,1⟩

def treeState334 : Shape := two ⟨2,0,1,0⟩ ⟨3,1,0,0⟩

def treeState335 : Shape := two ⟨2,0,1,0⟩ ⟨3,2,0,0⟩

def treeState336 : Shape := two ⟨2,0,1,1⟩ ⟨2,1,0,0⟩

def treeState337 : Shape := two ⟨2,0,1,1⟩ ⟨2,1,1,0⟩

def treeState338 : Shape := two ⟨2,0,1,1⟩ ⟨2,2,0,0⟩

def treeState339 : Shape := two ⟨2,0,1,1⟩ ⟨2,2,1,0⟩

def treeState340 : Shape := two ⟨2,0,1,1⟩ ⟨3,0,0,0⟩

def treeState341 : Shape := two ⟨2,0,1,1⟩ ⟨3,1,0,0⟩

def treeState342 : Shape := two ⟨2,0,1,1⟩ ⟨3,2,0,0⟩

def treeState343 : Shape := two ⟨2,1,0,0⟩ ⟨2,1,0,0⟩

def treeState344 : Shape := two ⟨2,1,0,0⟩ ⟨2,1,1,0⟩

def treeState345 : Shape := two ⟨2,1,0,0⟩ ⟨2,2,0,0⟩

def treeState346 : Shape := two ⟨2,1,0,0⟩ ⟨2,2,1,0⟩

def treeState347 : Shape := two ⟨2,1,0,0⟩ ⟨3,0,0,0⟩

def treeState348 : Shape := two ⟨2,1,0,0⟩ ⟨3,0,0,1⟩

def treeState349 : Shape := two ⟨2,1,0,0⟩ ⟨3,1,0,0⟩

def treeState350 : Shape := two ⟨2,1,0,0⟩ ⟨3,2,0,0⟩

def treeState351 : Shape := two ⟨2,1,0,0⟩ ⟨4,0,0,0⟩

def treeState352 : Shape := two ⟨2,1,0,0⟩ ⟨4,0,0,1⟩

def treeState353 : Shape := two ⟨2,1,0,0⟩ ⟨4,1,0,0⟩

def treeState354 : Shape := two ⟨2,1,1,0⟩ ⟨2,1,1,0⟩

def treeState355 : Shape := two ⟨2,1,1,0⟩ ⟨2,2,0,0⟩

def treeState356 : Shape := two ⟨2,1,1,0⟩ ⟨2,2,1,0⟩

def treeState357 : Shape := two ⟨2,1,1,0⟩ ⟨3,0,0,0⟩

def treeState358 : Shape := two ⟨2,1,1,0⟩ ⟨3,0,0,1⟩

def treeState359 : Shape := two ⟨2,1,1,0⟩ ⟨3,1,0,0⟩

def treeState360 : Shape := two ⟨2,1,1,0⟩ ⟨3,2,0,0⟩

def treeState361 : Shape := two ⟨2,2,0,0⟩ ⟨3,0,0,0⟩

def treeState362 : Shape := two ⟨2,2,0,0⟩ ⟨3,0,0,1⟩

def treeState363 : Shape := two ⟨2,2,0,0⟩ ⟨3,1,0,0⟩

def treeState364 : Shape := two ⟨2,2,0,0⟩ ⟨4,0,0,0⟩

def treeState365 : Shape := two ⟨2,2,0,0⟩ ⟨4,0,0,1⟩

def treeState366 : Shape := two ⟨2,2,0,0⟩ ⟨4,1,0,0⟩

def treeState367 : Shape := two ⟨2,2,1,0⟩ ⟨3,0,0,0⟩

def treeState368 : Shape := two ⟨2,2,1,0⟩ ⟨3,0,0,1⟩

def treeState369 : Shape := two ⟨2,2,1,0⟩ ⟨3,1,0,0⟩

def treeState370 : Shape := two ⟨3,0,0,0⟩ ⟨3,0,0,0⟩

def treeState371 : Shape := two ⟨3,0,0,0⟩ ⟨3,0,0,1⟩

def treeState372 : Shape := two ⟨3,0,0,0⟩ ⟨3,1,0,0⟩

def treeState373 : Shape := two ⟨3,0,0,0⟩ ⟨3,2,0,0⟩

def treeState374 : Shape := two ⟨3,0,0,1⟩ ⟨3,1,0,0⟩

def treeState375 : Shape := two ⟨3,0,0,1⟩ ⟨3,2,0,0⟩

def treeState376 : Shape := two ⟨3,1,0,0⟩ ⟨3,1,0,0⟩

def treeState377 : Shape := two ⟨3,1,0,0⟩ ⟨3,2,0,0⟩

def treeState378 : Shape := .spider ⟨0,0,1,1⟩

def treeState379 : Shape := .spider ⟨0,0,2,0⟩

def treeState380 : Shape := .spider ⟨0,1,2,0⟩

def treeState381 : Shape := .spider ⟨0,2,1,0⟩

def treeState382 : Shape := .spider ⟨0,2,2,0⟩

def treeState383 : Shape := .spider ⟨1,0,1,1⟩

def treeState384 : Shape := .spider ⟨1,2,1,0⟩

def treeState385 : Shape := .spider ⟨2,0,0,1⟩

def treeState386 : Shape := .spider ⟨2,0,1,0⟩

def treeState387 : Shape := .spider ⟨2,0,1,1⟩

def treeState388 : Shape := .spider ⟨2,1,1,0⟩

def treeState389 : Shape := .spider ⟨2,2,0,0⟩

def treeState390 : Shape := .spider ⟨2,2,1,0⟩

def treeState391 : Shape := .spider ⟨3,0,0,1⟩

def treeState392 : Shape := .spider ⟨3,2,0,0⟩

def treeState393 : Shape := .spider ⟨4,0,0,0⟩

def treeState394 : Shape := .spider ⟨4,0,0,1⟩

def treeState395 : Shape := .spider ⟨4,1,0,0⟩

def vector0 : Row := [(treeState339,1),(treeState189,-1)]

def vector1 : Row := [(treeState186,4),(treeState245,-2),(treeState294,-2),(treeState301,2),(treeState342,-1),(treeState368,-1)]

def vector2 : Row := [(treeState144,2),(treeState190,1),(treeState337,-2),(treeState356,-1)]

def vector3 : Row := [(treeState77,2),(treeState170,2),(treeState177,-2),(treeState183,-12),(treeState239,8),(treeState248,4),(treeState298,-12),(treeState322,5),(treeState338,5),(treeState365,-2),(treeState375,2)]

def vector4 : Row := [(treeState141,8),(treeState187,4),(treeState243,-4),(treeState267,-4),(treeState271,-2),(treeState277,4),(treeState296,-2),(treeState302,2),(treeState341,-2),(treeState358,-2),(treeState360,-1),(treeState369,-1)]

def vector5 : Row := [(treeState92,2),(treeState145,4),(treeState188,1),(treeState327,-2),(treeState331,-1),(treeState354,-4)]

def vector6 : Row := [(treeState71,4),(treeState80,2),(treeState164,4),(treeState174,-6),(treeState180,-8),(treeState212,4),(treeState244,10),(treeState282,4),(treeState289,-2),(treeState292,-14),(treeState325,5),(treeState362,-3)]

def vector7 : Row := [(treeState75,4),(treeState122,4),(treeState126,2),(treeState132,-4),(treeState138,-24),(treeState172,2),(treeState178,-2),(treeState184,-12),(treeState237,16),(treeState247,8),(treeState263,8),(treeState273,-24),(treeState275,4),(treeState299,-12),(treeState320,10),(treeState336,10),(treeState346,5),(treeState352,-4),(treeState355,5),(treeState366,-2),(treeState374,4),(treeState377,2)]

def vector8 : Row := [(treeState89,8),(treeState142,16),(treeState185,4),(treeState224,-4),(treeState228,-2),(treeState234,4),(treeState241,-4),(treeState269,-16),(treeState278,8),(treeState293,-2),(treeState300,2),(treeState333,-2),(treeState335,-1),(treeState340,-2),(treeState359,-8),(treeState367,-1)]

def vector9 : Row := [(treeState93,1),(treeState143,1),(treeState329,-2)]

def vector10 : Row := [(treeState23,4),(treeState32,-2),(treeState65,-4),(treeState76,-10),(treeState152,-2),(treeState159,1),(treeState168,14),(treeState206,16),(treeState215,-8),(treeState238,-16),(treeState286,8),(treeState321,-1)]

def vector11 : Row := [(treeState69,8),(treeState79,4),(treeState115,8),(treeState118,4),(treeState128,-12),(treeState130,2),(treeState135,-16),(treeState166,4),(treeState175,-6),(treeState181,-8),(treeState210,8),(treeState242,20),(treeState252,8),(treeState255,4),(treeState259,-4),(treeState265,-28),(treeState270,10),(treeState284,4),(treeState290,-2),(treeState295,-14),(treeState324,10),(treeState348,-6),(treeState350,5),(treeState363,-3)]

def vector12 : Row := [(treeState50,4),(treeState54,2),(treeState60,-4),(treeState73,4),(treeState86,-24),(treeState124,16),(treeState133,-8),(treeState139,-48),(treeState169,2),(treeState176,-2),(treeState182,-12),(treeState217,16),(treeState220,8),(treeState230,-24),(treeState232,4),(treeState246,8),(treeState261,32),(treeState274,-32),(treeState297,-12),(treeState306,10),(treeState310,5),(treeState316,-4),(treeState318,10),(treeState330,5),(treeState344,40),(treeState353,-8),(treeState364,-2),(treeState371,4),(treeState373,2),(treeState376,8)]

def vector13 : Row := [(treeState90,2),(treeState140,2),(treeState226,-2),(treeState235,1),(treeState266,-2),(treeState276,1),(treeState334,-1),(treeState357,-1)]

def vector14 : Row := [(treeState91,1),(treeState326,-1)]

def vector15 : Row := [(treeState26,2),(treeState35,-1),(treeState70,-4),(treeState147,-2),(treeState156,1),(treeState162,4),(treeState211,-2),(treeState280,2)]

def vector16 : Row := [(treeState21,8),(treeState30,-4),(treeState63,-8),(treeState74,-20),(treeState96,4),(treeState101,-4),(treeState104,-2),(treeState108,2),(treeState112,-4),(treeState120,28),(treeState125,-10),(treeState154,-2),(treeState160,1),(treeState171,14),(treeState205,32),(treeState214,-16),(treeState236,-32),(treeState249,16),(treeState256,16),(treeState257,-8),(treeState262,-16),(treeState287,8),(treeState319,-2),(treeState345,-1)]

def vector17 : Row := [(treeState43,8),(treeState46,4),(treeState56,-12),(treeState58,2),(treeState67,8),(treeState78,4),(treeState83,-16),(treeState116,32),(treeState129,-16),(treeState136,-32),(treeState163,4),(treeState173,-6),(treeState179,-8),(treeState195,8),(treeState198,4),(treeState202,-4),(treeState208,8),(treeState222,-28),(treeState227,10),(treeState240,20),(treeState253,32),(treeState260,-8),(treeState268,-16),(treeState281,4),(treeState288,-2),(treeState291,-14),(treeState312,-6),(treeState314,5),(treeState323,10),(treeState349,8),(treeState361,-3)]

def vector18 : Row := [(treeState52,2),(treeState61,-1),(treeState87,-6),(treeState121,2),(treeState131,-1),(treeState137,-6),(treeState218,8),(treeState231,-4),(treeState272,-4),(treeState308,5),(treeState317,-1),(treeState328,5),(treeState351,-1),(treeState372,2)]

def vector19 : Row := [(treeState88,2),(treeState223,-2),(treeState233,1),(treeState332,-1)]

def vector20 : Row := [(treeState22,2),(treeState31,-1),(treeState64,-2),(treeState150,1)]

def vector21 : Row := [(treeState25,4),(treeState34,-2),(treeState68,-8),(treeState97,-4),(treeState98,2),(treeState105,2),(treeState106,-1),(treeState113,8),(treeState117,-4),(treeState148,-2),(treeState157,1),(treeState165,4),(treeState209,-4),(treeState250,4),(treeState254,-2),(treeState283,2)]

def vector22 : Row := [(treeState4,4),(treeState9,-4),(treeState12,-2),(treeState16,2),(treeState19,8),(treeState28,-4),(treeState37,-8),(treeState40,-4),(treeState48,28),(treeState53,-10),(treeState72,-20),(treeState94,16),(treeState102,-16),(treeState109,4),(treeState110,-16),(treeState123,16),(treeState151,-2),(treeState158,1),(treeState167,14),(treeState191,-32),(treeState192,16),(treeState199,16),(treeState200,-8),(treeState204,32),(treeState213,-16),(treeState219,-16),(treeState285,8),(treeState304,-2),(treeState309,-1),(treeState343,-4)]

def vector23 : Row := [(treeState44,4),(treeState57,-2),(treeState84,-4),(treeState114,4),(treeState127,-2),(treeState134,-4),(treeState196,4),(treeState203,-1),(treeState225,-2),(treeState251,4),(treeState258,-1),(treeState264,-2),(treeState313,1),(treeState347,1)]

def vector24 : Row := [(treeState49,2),(treeState59,-1),(treeState85,-6),(treeState216,4),(treeState229,-4),(treeState305,5),(treeState315,-1),(treeState370,1)]

def vector25 : Row := [(treeState20,4),(treeState29,-2),(treeState62,-4),(treeState95,2),(treeState99,2),(treeState103,-1),(treeState111,-2),(treeState153,1)]

def vector26 : Row := [(treeState5,4),(treeState6,-2),(treeState13,-2),(treeState14,1),(treeState24,-4),(treeState33,2),(treeState41,-8),(treeState45,4),(treeState66,8),(treeState146,2),(treeState155,-1),(treeState161,-4),(treeState193,-4),(treeState197,2),(treeState207,4),(treeState279,-2)]

def vector27 : Row := [(treeState5,20),(treeState6,-10),(treeState13,-10),(treeState14,5),(treeState24,-20),(treeState33,10),(treeState41,-40),(treeState45,20),(treeState66,40),(treeState146,10),(treeState155,-5),(treeState161,-20),(treeState193,-20),(treeState197,10),(treeState207,20),(treeState279,-10),(treeState382,-2),(treeState387,2),(treeState390,1),(treeState394,-1)]

def vector28 : Row := [(treeState2,4),(treeState10,-4),(treeState17,1),(treeState38,-8),(treeState51,4),(treeState81,4),(treeState100,-4),(treeState107,1),(treeState119,4),(treeState307,-2)]

def vector29 : Row := [(treeState42,4),(treeState55,-2),(treeState82,-4),(treeState194,4),(treeState201,-1),(treeState221,-2),(treeState311,1)]

def vector30 : Row := [(treeState0,4),(treeState3,-2),(treeState7,-2),(treeState11,1),(treeState18,-4),(treeState27,2),(treeState39,2),(treeState149,-1)]

def vector31 : Row := [(treeState0,12),(treeState3,-6),(treeState7,-6),(treeState11,3),(treeState18,-12),(treeState27,6),(treeState39,6),(treeState149,-3),(treeState383,4),(treeState384,-2),(treeState391,-2),(treeState392,1)]

def vector32 : Row := [(treeState0,20),(treeState3,-10),(treeState7,-10),(treeState11,5),(treeState18,-20),(treeState27,10),(treeState39,10),(treeState149,-5),(treeState383,8),(treeState384,-4),(treeState391,-4),(treeState392,2)]

def vector33 : Row := [(treeState380,4),(treeState388,-4),(treeState395,1)]

def vector34 : Row := [(treeState1,4),(treeState8,-4),(treeState15,1),(treeState36,-4),(treeState47,4),(treeState303,-1)]

def vector35 : Row := [(treeState378,4),(treeState381,-2),(treeState385,-2),(treeState389,1)]

def vector36 : Row := [(treeState379,4),(treeState386,-4),(treeState393,1)]

theorem zeroVector : ∀ w, eval [] w = 0 := by intro w; rfl

theorem vanishes36 : ∀ w, eval vector36 w = 0 :=
  zero_from_children (s := []) (t := []) (j := 0) (k := 0) (by decide) (by decide) (by decide) zeroVector zeroVector

theorem vanishes35 : ∀ w, eval vector35 w = 0 :=
  zero_from_children (s := []) (t := []) (j := 0) (k := 0) (by decide) (by decide) (by decide) zeroVector zeroVector

theorem vanishes34 : ∀ w, eval vector34 w = 0 :=
  zero_from_children (s := vector36) (t := []) (j := 1) (k := 0) (by decide) (by decide) (by decide) vanishes36 zeroVector

theorem vanishes33 : ∀ w, eval vector33 w = 0 :=
  zero_from_children (s := []) (t := vector36) (j := 0) (k := 1) (by decide) (by decide) (by decide) zeroVector vanishes36

theorem vanishes32 : ∀ w, eval vector32 w = 0 :=
  zero_from_children (s := vector35) (t := []) (j := 7) (k := 0) (by decide) (by decide) (by decide) vanishes35 zeroVector

theorem vanishes31 : ∀ w, eval vector31 w = 0 :=
  zero_from_children (s := vector35) (t := []) (j := 4) (k := 0) (by decide) (by decide) (by decide) vanishes35 zeroVector

theorem vanishes30 : ∀ w, eval vector30 w = 0 :=
  zero_from_children (s := vector35) (t := []) (j := 1) (k := 0) (by decide) (by decide) (by decide) vanishes35 zeroVector

theorem vanishes29 : ∀ w, eval vector29 w = 0 :=
  zero_from_children (s := vector34) (t := []) (j := -1) (k := 0) (by decide) (by decide) (by decide) vanishes34 zeroVector

theorem vanishes28 : ∀ w, eval vector28 w = 0 :=
  zero_from_children (s := vector33) (t := vector34) (j := 1) (k := 2) (by decide) (by decide) (by decide) vanishes33 vanishes34

theorem vanishes27 : ∀ w, eval vector27 w = 0 :=
  zero_from_children (s := vector32) (t := vector33) (j := 3) (k := -1) (by decide) (by decide) (by decide) vanishes32 vanishes33

theorem vanishes26 : ∀ w, eval vector26 w = 0 :=
  zero_from_children (s := vector31) (t := []) (j := 1) (k := 0) (by decide) (by decide) (by decide) vanishes31 zeroVector

theorem vanishes25 : ∀ w, eval vector25 w = 0 :=
  zero_from_children (s := []) (t := vector30) (j := 0) (k := -1) (by decide) (by decide) (by decide) zeroVector vanishes30

theorem vanishes24 : ∀ w, eval vector24 w = 0 :=
  zero_from_children (s := vector29) (t := []) (j := 3) (k := 0) (by decide) (by decide) (by decide) vanishes29 zeroVector

theorem vanishes23 : ∀ w, eval vector23 w = 0 :=
  zero_from_children (s := vector28) (t := vector29) (j := -1) (k := 2) (by decide) (by decide) (by decide) vanishes28 vanishes29

theorem vanishes22 : ∀ w, eval vector22 w = 0 :=
  zero_from_children (s := vector27) (t := vector28) (j := -2) (k := 6) (by decide) (by decide) (by decide) vanishes27 vanishes28

theorem vanishes21 : ∀ w, eval vector21 w = 0 :=
  zero_from_children (s := vector25) (t := vector26) (j := 3) (k := -1) (by decide) (by decide) (by decide) vanishes25 vanishes26

theorem vanishes20 : ∀ w, eval vector20 w = 0 :=
  zero_from_children (s := []) (t := vector25) (j := 0) (k := 1) (by decide) (by decide) (by decide) zeroVector vanishes25

theorem vanishes19 : ∀ w, eval vector19 w = 0 :=
  zero_from_children (s := vector24) (t := []) (j := -1) (k := 0) (by decide) (by decide) (by decide) vanishes24 zeroVector

theorem vanishes18 : ∀ w, eval vector18 w = 0 :=
  zero_from_children (s := vector23) (t := vector24) (j := 3) (k := 2) (by decide) (by decide) (by decide) vanishes23 vanishes24

theorem vanishes17 : ∀ w, eval vector17 w = 0 :=
  zero_from_children (s := vector22) (t := vector23) (j := -2) (k := 12) (by decide) (by decide) (by decide) vanishes22 vanishes23

theorem vanishes16 : ∀ w, eval vector16 w = 0 :=
  zero_from_children (s := vector21) (t := vector22) (j := 10) (k := 1) (by decide) (by decide) (by decide) vanishes21 vanishes22

theorem vanishes15 : ∀ w, eval vector15 w = 0 :=
  zero_from_children (s := vector20) (t := vector21) (j := 3) (k := 1) (by decide) (by decide) (by decide) vanishes20 vanishes21

theorem vanishes14 : ∀ w, eval vector14 w = 0 :=
  zero_from_children (s := vector19) (t := []) (j := 2) (k := 0) (by decide) (by decide) (by decide) vanishes19 zeroVector

theorem vanishes13 : ∀ w, eval vector13 w = 0 :=
  zero_from_children (s := vector18) (t := vector19) (j := -1) (k := 2) (by decide) (by decide) (by decide) vanishes18 vanishes19

theorem vanishes12 : ∀ w, eval vector12 w = 0 :=
  zero_from_children (s := vector17) (t := vector18) (j := 3) (k := 12) (by decide) (by decide) (by decide) vanishes17 vanishes18

theorem vanishes11 : ∀ w, eval vector11 w = 0 :=
  zero_from_children (s := vector16) (t := vector17) (j := -2) (k := 1) (by decide) (by decide) (by decide) vanishes16 vanishes17

theorem vanishes10 : ∀ w, eval vector10 w = 0 :=
  zero_from_children (s := vector15) (t := vector16) (j := 10) (k := 1) (by decide) (by decide) (by decide) vanishes15 vanishes16

theorem vanishes9 : ∀ w, eval vector9 w = 0 :=
  zero_from_children (s := vector13) (t := vector14) (j := 2) (k := 2) (by decide) (by decide) (by decide) vanishes13 vanishes14

theorem vanishes8 : ∀ w, eval vector8 w = 0 :=
  zero_from_children (s := vector12) (t := vector13) (j := -1) (k := 12) (by decide) (by decide) (by decide) vanishes12 vanishes13

theorem vanishes7 : ∀ w, eval vector7 w = 0 :=
  zero_from_children (s := vector11) (t := vector12) (j := 3) (k := 1) (by decide) (by decide) (by decide) vanishes11 vanishes12

theorem vanishes6 : ∀ w, eval vector6 w = 0 :=
  zero_from_children (s := vector10) (t := vector11) (j := -2) (k := 1) (by decide) (by decide) (by decide) vanishes10 vanishes11

theorem vanishes5 : ∀ w, eval vector5 w = 0 :=
  zero_from_children (s := vector8) (t := vector9) (j := 1) (k := 6) (by decide) (by decide) (by decide) vanishes8 vanishes9

theorem vanishes4 : ∀ w, eval vector4 w = 0 :=
  zero_from_children (s := vector7) (t := vector8) (j := -1) (k := 1) (by decide) (by decide) (by decide) vanishes7 vanishes8

theorem vanishes3 : ∀ w, eval vector3 w = 0 :=
  zero_from_children (s := vector6) (t := vector7) (j := 3) (k := 1) (by decide) (by decide) (by decide) vanishes6 vanishes7

theorem vanishes2 : ∀ w, eval vector2 w = 0 :=
  zero_from_children (s := vector4) (t := vector5) (j := 1) (k := 1) (by decide) (by decide) (by decide) vanishes4 vanishes5

theorem vanishes1 : ∀ w, eval vector1 w = 0 :=
  zero_from_children (s := vector3) (t := vector4) (j := -1) (k := 1) (by decide) (by decide) (by decide) vanishes3 vanishes4

theorem vanishes0 : ∀ w, eval vector0 w = 0 :=
  zero_from_children (s := vector1) (t := vector2) (j := -1) (k := -1) (by decide) (by decide) (by decide) vanishes1 vanishes2

end DoubleHubPeel

namespace DoubleHubPeel
def markedDoubleAtFive : Shape → Bool
  | .pair a b => (a.degree == 4 && decide (0 < a.blackTwo)) || (b.degree == 4 && decide (0 < b.blackTwo))
  | _ => false
end DoubleHubPeel

open DoubleHubPeel in
theorem two_hub_complete_peeling_word_collision :
    markedDoubleAtFive (two ⟨2,2,1,0⟩ ⟨2,0,1,1⟩) = true ∧
    markedDoubleAtFive (two ⟨4,0,0,1⟩ ⟨0,2,2,0⟩) = false ∧
    ∀ w : List Bool,
      count w (two ⟨2,2,1,0⟩ ⟨2,0,1,1⟩) = count w (two ⟨4,0,0,1⟩ ⟨0,2,2,0⟩) := by
  refine ⟨by decide,by decide,?_⟩
  intro w
  have h := vanishes0 w
  change 1 * count w (two ⟨2,2,1,0⟩ ⟨2,0,1,1⟩) + ((-1) * count w (two ⟨4,0,0,1⟩ ⟨0,2,2,0⟩) + 0) = 0 at h
  linarith
