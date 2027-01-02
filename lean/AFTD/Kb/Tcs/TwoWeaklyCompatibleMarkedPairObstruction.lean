import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_marked_pair_obstruction

Topic: combinatorics   Node: bca80938ebce

Provenance: helper lemma. OP-3554, IN-3552. Applying the four-private trace obstruction from arXiv:2612.01710, section 2 to residual generating pairs of the three-drop fan. See experiments 101909, 101910 and 101922.

On labels 0 through 8 choose independently at each of the three tags 3,4,5 any of the six permutations of 0,1,2. For each tag include the other two tags together with every suffix of its permutation, including empty and full suffixes. Include {0,1,3}, {0,2,3}, {0,1,2,3}, {1,2,6}, and finally either {0,1,6} or {0,1,7}. For every choice the resulting family violates 2-weak compatibility.
-/

namespace SplitSleeve
open Finset

def cut (w : Fin 6) (j : ℕ) : ℕ :=
  if j = 0 then 7
  else if j = 1 then 7-2^(w.val/2)
  else if j = 2 then ([4,2,4,1,2,1] : List ℕ)[w.val]?.getD 0
  else 0

def mask (u v w : Fin 6) (b : Bool) (i : Fin 17) : ℕ :=
  if i.val < 5 then ([11,13,15,70,if b then 131 else 67] : List ℕ)[i.val]?.getD 0
  else if i.val < 9 then 48 + cut u (i.val - 5)
  else if i.val < 13 then 40 + cut v (i.val - 9)
  else 24 + cut w (i.val - 13)

def grid (u v w : Fin 6) (b : Bool) (i : Fin 17) (a : Fin 9) : Bool :=
  (mask u v w b i).testBit a.val

def family (u v w : Fin 6) (b : Bool) :=
  univ.image (fun i => univ.filter (fun a => grid u v w b i a))

def sel (u v w : Fin 6) (b : Bool) : ℕ :=
  if u.val < 2 then 0
  else if v.val < 2 then 1
  else if w.val < 2 then 2
  else
    let a := if u.val < 4 then 0 else u.val-3
    let k := 32*a + 8*(v.val-2) + 2*(w.val-2) + (if b then 1 else 0)
    ([4,8,4,9,4,11,4,9, 4,8,3,3,4,10,3,3, 4,8,4,9,4,13,4,9, 4,8,3,3,4,10,3,3,
      7,7,7,7,5,5,12,15, 7,7,3,3,5,5,3,3, 6,6,6,6,5,5,6,6, 12,14,3,3,5,5,3,3,
      7,7,7,7,5,5,16,18, 7,7,3,3,5,5,3,3, 6,6,6,6,5,5,6,6, 17,19,3,3,5,5,3,3] : List ℕ)[k]?.getD 0

def witness (u v w : Fin 6) (b : Bool) :
    Fin 9 × Fin 9 × Finset (Fin 9) × Finset (Fin 17) :=
  match sel u v w b with
  | 0 => (0,3,{1,2,5,6},{0,1,3,6})
  | 1 => (7,8,{0,1,2,3},{10,1,0,5})
  | 2 => (7,8,{0,1,2,3},{14,1,0,5})
  | 3 => (0,3,{1,2,4,5},{0,1,15,11})
  | 4 => (1,6,{0,2,3,5},{4,3,6,1})
  | 5 => (2,6,{0,1,3,4},{15,3,6,0})
  | 6 => (2,6,{0,1,3,5},{11,3,6,0})
  | 7 => (2,3,{1,4,5,8},{2,14,10,6})
  | 8 => (1,6,{0,2,3,4},{15,3,6,1})
  | 9 => (1,7,{0,2,3,4},{4,15,6,1})
  | 10 => (1,7,{0,2,3,5},{4,11,6,1})
  | 11 => (1,6,{0,2,3,5},{11,3,6,1})
  | 12 => (4,5,{0,1,2,6},{3,7,4,2})
  | 13 => (0,1,{2,4,5,7},{2,14,10,4})
  | 14 => (0,3,{1,4,5,8},{2,14,11,7})
  | 15 => (0,3,{1,4,5,8},{2,15,10,7})
  | 16 => (1,6,{0,3,4,5},{4,7,10,15})
  | 17 => (1,6,{0,3,4,5},{4,7,11,14})
  | 18 => (1,7,{0,3,4,5},{4,7,10,15})
  | _ => (1,7,{0,3,4,5},{4,7,11,14})

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
lemma cert : ∀ (u v w : Fin 6) (d : Bool),
    let W := witness u v w d
    let p := W.1
    let q := W.2.1
    let A := W.2.2.1
    let R := grid u v w d
    p ≠ q ∧ p ∉ A ∧ q ∉ A ∧ A.card = 4 ∧ ∀ a ∈ A, ∃ i ∈ W.2.2.2,
      (R i p ↔ R i q) ∧ (∀ b ∈ A, ((R i b ↔ R i p) ↔ b = a)) := by
  decide +kernel

end SplitSleeve

theorem two_weakly_compatible_marked_pair_obstruction
    (u v w : Fin 6) (d : Bool) :
    ¬ split_sides_two_weakly_compatible (SplitSleeve.family u v w d) := by
  intro h
  apply h
  obtain ⟨hne,hp,hq,hc,H⟩ := SplitSleeve.cert u v w d
  refine ⟨_,_,_,hne,hp,hq,hc,?_⟩
  intro a ha
  obtain ⟨i,_,hi⟩ := H a ha
  refine ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,?_⟩
  simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hi
