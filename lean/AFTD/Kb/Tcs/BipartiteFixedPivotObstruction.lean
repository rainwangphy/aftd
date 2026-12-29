import AFTD.Prelude
import AFTD.Kb.Tcs.BipartitePinnedSquareRequiresSix

/-!
# bipartite_fixed_pivot_obstruction

Topic: graphs   Node: 8b6f4f96a219

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. Strategy obstruction from experiments 91820, 91827 and 91851 on the six-link route in IN-3375.

Use RowPivot.start, the explicit four columns of directed row pairs. A list of columns is valid if each column has five pairs using each row numbered zero through nine once, there are four columns and each row occurs as a first coordinate twice in total. Cancel pairs in opposite directions from the flattened list. The off-pivot cost for z first omits all pairs incident with z, then counts the uncanceled pairs. Turn at pivot z takes a column index 0 through 3 and pair index 0 through 4. Use the endpoint of that pair on the same side as z (first or second coordinate) and swap that row label with z everywhere in the chosen column. If the resulting off-pivot cost exceeds two skip the turn instead. The theorem asserts all three conclusions simultaneously. The starting array is valid. Its canceled list is exactly [(1,8),(4,1),(0,4),(8,0)] in this order. For every x from 0 through 3, using fixed pivot z given by the corresponding entry of [0,1,4,8], and every finite list of turns, the off-pivot cost after executing the list from left to right starting at start is two.
-/

namespace RowPivot
abbrev M := List (List (ℕ × ℕ))
abbrev Choice := Fin 4 × Fin 5

def start : M :=
  [[(1,8),(4,3),(5,2),(7,0),(9,6)],[(0,7),(2,5),(4,1),(9,8),(6,3)],
   [(0,4),(2,1),(5,7),(8,9),(3,6)],[(1,2),(3,4),(6,9),(7,5),(8,0)]]

def off (z : ℕ) (L : M) :=
  (PinnedSquare.cancel (L.flatten.filter fun e => e.1 != z && e.2 != z)).length

def exchange (z : ℕ) (f : List (ℕ × ℕ)) (j : Fin 5) :=
  let e := f[j.val]?.getD (z,z)
  let w := if f.any (fun a => a.1 == z) then e.1 else e.2
  let t (x : ℕ) := if x = z then w else if x = w then z else x
  f.map (fun p => (t p.1,t p.2))

def turn (z : ℕ) (L : M) (c : Choice) :=
  let R := L.set c.1.val (exchange z (L[c.1.val]?.getD []) c.2)
  if off z R ≤ 2 then R else L

def pivot (x : Fin 4) : ℕ := if x = 0 then 0 else if x = 1 then 1 else if x = 2 then 4 else 8

def first (x : Fin 4) : Choice :=
  if x = 0 then (0,0) else if x = 1 then (2,0) else if x = 2 then (0,0) else (1,2)

def second (x : Fin 4) : Choice :=
  if x = 0 then (1,2) else if x = 1 then (3,4) else if x = 2 then (3,4) else (2,0)

def states (x i : Fin 4) :=
  let G := if i = 1 ∨ i = 3 then turn (pivot x) start (first x) else start
  if i = 2 ∨ i = 3 then turn (pivot x) G (second x) else G

set_option maxHeartbeats 3200000 in
lemma closed : ∀ x i : Fin 4, ∀ j : Fin 4, ∀ k : Fin 5,
    ∃ h : Fin 4, turn (pivot x) (states x i) (j,k) = states x h := by
  decide +kernel

lemma stay (x : Fin 4) (l : List Choice) (i : Fin 4) :
    ∃ h : Fin 4, l.foldl (turn (pivot x)) (states x i) = states x h := by
  induction l generalizing i with
  | nil => exact ⟨i,rfl⟩
  | cons c l ih =>
    obtain ⟨h,hc⟩ := closed x i c.1 c.2
    rw [List.foldl_cons,hc]
    exact ih h

def valid (L : M) : Bool :=
  L.length == 4 && L.all (fun f => f.length == 5 &&
    (List.range 10).all fun i => (f.map Prod.fst ++ f.map Prod.snd).count i == 1) &&
    (List.range 10).all (fun i => (L.flatten.map Prod.fst).count i == 2)

end RowPivot

open RowPivot in
theorem bipartite_fixed_pivot_obstruction :
    valid start = true ∧
    PinnedSquare.cancel start.flatten = [(1,8),(4,1),(0,4),(8,0)] ∧
    ∀ x : Fin 4, ∀ w : List Choice, off (pivot x) (w.foldl (turn (pivot x)) start) = 2 := by
  refine ⟨by decide, by decide, ?_⟩
  intro x w
  obtain ⟨i,hi⟩ := stay x w 0
  change off (pivot x) (w.foldl (turn (pivot x)) (states x 0)) = 2
  rw [hi]
  exact (show ∀ x i : Fin 4, off (pivot x) (states x i) = 2 by decide +kernel) x i
