import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_interior_grid_obstruction

Topic: combinatorics   Node: 44d921123639

Provenance: helper lemma. OP-3554, IN-3552. Applying the four-private trace obstruction from arXiv:2612.01710, section 2 to residual generating pairs of the three-drop fan. See experiments 101859, 101862, 101868, 101870, 101881 and 101886.

Use labels 0 through 10. Write x_i=i and y_i=4+i for i from 0 through 3. For each of two types form 25 sets from any prefix of each of the two lists x and y, including empty and full prefixes, taking their union. In the second type only, one may reverse the entire x list before taking prefixes. Adjoin 8 to just the second type. For each type fix independently one Boolean operation from the list false, AND, first input, second input, OR, true. Within that type for j=1 and 2 include label 8+j exactly when the operation on the membership bits for x_j and y_j returns true. Finally add the set {1,5,9} with label 10 optionally included. For every choice the resulting family on Fin 11 violates 2-weak compatibility.
-/

namespace SplitInterior
open Finset

def table (t : Fin 6) (x y : Bool) : Bool :=
  match t.val with
  | 0 => false
  | 1 => x && y
  | 2 => x
  | 3 => y
  | 4 => x || y
  | _ => true

def grid (rev : Bool) (f g : Fin 6) (d : Bool) (i : Fin 51) (a : Fin 11) : Bool :=
  if i.val = 50 then
    a.val == 1 || a.val == 5 || a.val == 9 || (a.val == 10 && d)
  else
    let b := decide (25 ≤ i.val)
    let x := fun j : ℕ => decide ((if b && rev then 3-j else j) < i.val % 25 / 5)
    let y := fun j : ℕ => decide (j < i.val % 5)
    if a.val < 4 then x a.val
    else if a.val < 8 then y (a.val - 4)
    else if a.val = 8 then b
    else table (if b then g else f) (x (a.val-8)) (y (a.val-8))

def family (rev : Bool) (f g : Fin 6) (d : Bool) :=
  univ.image (fun i => univ.filter (fun a => grid rev f g d i a))

def sel (rev : Bool) (f g : Fin 6) : ℕ :=
  let k := (if rev then 36 else 0) + 6*f.val + g.val
  ([2,2,2,8,5,5, 2,2,2,8,5,5, 2,2,2,9,7,7, 8,8,11,0,0,0, 6,6,7,0,0,0, 6,6,7,0,0,0,
    3,3,1,3,1,1, 3,3,1,3,1,1, 4,4,1,9,1,1, 3,3,10,0,0,0, 4,4,4,0,0,0, 4,4,4,0,0,0] : List ℕ)[k]?.getD 0

def witness (rev : Bool) (f g : Fin 6) :
    Fin 11 × Fin 11 × Finset (Fin 11) × Finset (Fin 51) :=
  match sel rev f g with
  | 0 => (5,9,{0,1,7,8},{8,50,4,28})
  | 1 => (1,9,{0,4,5,7},{45,41,50,8})
  | 2 => (1,9,{0,5,7,8},{29,50,33,9})
  | 3 => (5,9,{0,1,4,8},{41,50,45,21})
  | 4 => (1,9,{3,4,5,7},{29,16,50,38})
  | 5 => (9,10,{0,3,4,7},{40,9,28,21})
  | 6 => (9,10,{0,3,4,7},{15,34,3,46})
  | 7 => (1,9,{3,4,5,8},{20,16,50,40})
  | 8 => (5,9,{1,3,4,8},{50,41,45,21})
  | 9 => (6,7,{3,4,8,9},{27,9,21,46})
  | 10 => (9,10,{0,3,4,7},{34,40,3,21})
  | _ => (2,3,{0,4,8,9},{20,35,9,31})

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma cert : ∀ (rev : Bool) (f g : Fin 6) (d : Bool),
    let W := witness rev f g
    let p := W.1
    let q := W.2.1
    let A := W.2.2.1
    let R := grid rev f g d
    p ≠ q ∧ p ∉ A ∧ q ∉ A ∧ A.card = 4 ∧ ∀ a ∈ A, ∃ i ∈ W.2.2.2,
      (R i p ↔ R i q) ∧ (∀ b ∈ A, ((R i b ↔ R i p) ↔ b = a)) := by
  decide +kernel

end SplitInterior

theorem two_weakly_compatible_interior_grid_obstruction
    (rev : Bool) (f g : Fin 6) (d : Bool) :
    ¬ split_sides_two_weakly_compatible (SplitInterior.family rev f g d) := by
  intro h
  apply h
  obtain ⟨hne,hp,hq,hc,H⟩ := SplitInterior.cert rev f g d
  refine ⟨_,_,_,hne,hp,hq,hc,?_⟩
  intro a ha
  obtain ⟨i,_,hi⟩ := H a ha
  refine ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hi
