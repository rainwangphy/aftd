import AFTD.Prelude

/-!
# bipartite_pinned_square_requires_six

Topic: graphs   Node: 425604c0f1ee

Provenance: original. Related work: Obstruction to the bounded-switch extension approach to OP-3897, arXiv:2612.27174 section 6, IN-3375 experiments 91569, 91572, 91573 and 91579.

Use the concrete lists pos, old and pin of PinnedSquare, indexed from zero. Each column has three positive rows in pos, with a schedule giving the corresponding three negative targets. Valid means six lists giving a permutation of the six rows in each column after concatenating the positive and target lists. Cost counts directed pairs left after canceling all opposite pairs. A move (j,k) swaps targets in column j, positions 0 and 1 for k=0, 0 and 2 for k=1, 1 and 2 for k=2. The step at budget b skips a move if j is 1 or 5 and k is nonzero, or if the resulting cost exceeds b. The conclusion is the conjunction of all ten assertions below.
(1) old is valid.
(2) old has cost zero.
(3) Every row numbered 0 through 5 occurs three times in the flattened positive lists.
(4) Exactly four positive lists contain just one of rows 2 and 5.
(5) The targets at columns 1 and 5 of old are respectively [4,5,0] and [2,3,4].
(6) The targets at columns 1 and 5 of pin are respectively [4,0,5] and [4,3,2].
(7) pin is valid.
(8) pin has cost four.
(9) Starting from pin, executing any finite list of moves from left to right with budget four gives cost four.
(10) Starting from pin, executing the specific list [(0,1),(1,0),(2,2),(4,2)] from left to right with budget six gives cost zero.
-/

namespace PinnedSquare
abbrev Schedule := List (List ℕ)
abbrev Move := Fin 6 × Fin 3

def pos : Schedule := [[0,2,3],[1,3,2],[2,4,5],[3,4,5],[0,1,4],[0,1,5]]
def old : Schedule := [[4,5,1],[4,5,0],[0,1,3],[1,0,2],[2,3,5],[2,3,4]]

def valid (L : Schedule) : Bool :=
  L.length == 6 && (pos.zip L).all fun z =>
    z.1.length == 3 && z.2.length == 3 &&
    [0,1,2,3,4,5].all (fun i => (z.1 ++ z.2).count i == 1)

def cancel : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (a,b)::t =>
    let r := cancel t
    if (b,a) ∈ r then r.erase (b,a) else (a,b)::r

def cost (L : Schedule) := (cancel (pos.flatten.zip L.flatten)).length

def exch (L : Schedule) (z : Move) : Schedule :=
  match L[z.1.val]? with
  | some [a,b,c] =>
    L.set z.1.val (if z.2 = 0 then [b,a,c] else if z.2 = 1 then [c,b,a] else [a,c,b])
  | _ => L

def pin := exch (exch old (1,2)) (5,1)
def step (k : ℕ) (L : Schedule) (z : Move) : Schedule :=
  if (z.1 = 1 ∨ z.1 = 5) ∧ z.2 ≠ 0 then L else
    let R := exch L z
    if cost R ≤ k then R else L

def orbit (i : Fin 4) :=
  if i = 0 then pin else
    let a := exch pin (5,0)
    if i = 1 then a else if i = 2 then exch a (0,2) else exch a (3,0)

lemma closed : ∀ i : Fin 4, ∀ y : Fin 6, ∀ k : Fin 3,
    ∃ j : Fin 4, step 4 (orbit i) (y,k) = orbit j := by
  decide +kernel

lemma trapped (w : List Move) (i : Fin 4) :
    ∃ j : Fin 4, w.foldl (step 4) (orbit i) = orbit j := by
  induction w generalizing i with
  | nil => exact ⟨i,rfl⟩
  | cons z w ih =>
    obtain ⟨j,hj⟩ := closed i z.1 z.2
    rw [List.foldl_cons,hj]
    exact ih j

end PinnedSquare

open PinnedSquare in
theorem bipartite_pinned_square_requires_six :
    valid old = true ∧ cost old = 0 ∧
    (∀ i ∈ [0,1,2,3,4,5], pos.flatten.count i = 3) ∧
    ((pos.filter fun ys => decide (2 ∈ ys) != decide (5 ∈ ys)).length = 4) ∧
    (old[1]? = some [4,5,0] ∧ old[5]? = some [2,3,4]) ∧
    (pin[1]? = some [4,0,5] ∧ pin[5]? = some [4,3,2]) ∧
    valid pin = true ∧ cost pin = 4 ∧
    (∀ w : List Move, cost (w.foldl (step 4) pin) = 4) ∧
    cost ([(0,1),(1,0),(2,2),(4,2)].foldl (step 6) pin) = 0 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,?_,by decide +kernel⟩
  intro w
  obtain ⟨i,hi⟩ := trapped w 0
  change cost (w.foldl (step 4) (orbit 0)) = 4
  rw [hi]
  exact (show ∀ j : Fin 4, cost (orbit j) = 4 by decide +kernel) i
