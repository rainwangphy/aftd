import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLinkIncompatible
import AFTD.Kb.GameTheoryEconomics.Ef1FourPathObstruction

/-!
# ef1_four_invariant_correction

Topic: fair_division   Node: a484cb974db4

Provenance: helper lemma. Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Obstruction to an invariant correction in the parity approach to OP-4560 and the second vacancy round.

There exists a single table of ranks on four fixed bases with three movable items for which four identical observers cannot all be assigned in any completion, and three identical observers cannot be assigned with slot 2 reserved in any completion. Comparisons only delete movable items. On all 64 placements count the six orders of deleting two different items in which the successive favorite labels are 0,1,2 in any order. The count is one at placement 012, two at 021, and zero elsewhere. On the cube with destinations 01,12,23 label each board by the favorite slot. The number of vertex-edge-square flags bearing 0,1,2 in any order stays odd upon adding any natural weight per flag depending only on its normalized ordered favorite triple, up to permutations preserving the two rows.
-/

namespace EfCorrection
open EfLink
abbrev Colors := ℕ × ℕ × ℕ

/-- Six orders for erasing two of the three path items.
Unused destinations are coded as 4. -/
def localFlags (r a b c : ℕ) : List Colors :=
  let L := fun (u v w : ℕ) => winner r (u,v,w,4)
  let f := L a b c
  [(f,L 4 b c,L 4 4 c),(f,L 4 b c,L 4 b 4),
   (f,L a 4 c,L 4 4 c),(f,L a 4 c,L a 4 4),
   (f,L a b 4,L 4 b 4),(f,L a b 4,L a 4 4)]

def flags (r : ℕ) : List Colors :=
  [0,1].flatMap fun a => [1,2].flatMap fun b => [2,3].flatMap (localFlags r a b)

/-- Normalize an ordered triple of slots by making its first entry 0,
its mate 1, and naming the other row in order of first appearance. -/
def rel (a b : ℕ) : ℕ := if a = b then 0 else if a ^^^ b = 1 then 1 else 2

def tag (x : Colors) : ℕ :=
  let (a,b,c) := x
  let u := rel a b
  let v := rel a c
  4*u + if u = 2 ∧ v = 2 ∧ b ≠ c then 3 else v

def count (r : ℕ) := ((flags r).map (fun t => EfPath.hit t.1 t.2.1 t.2.2)).sum

/-- When slot two is reserved, only slots zero, one and three remain. -/
def unavailable (r : ℕ) : Bool :=
  slots.all fun a => slots.all fun b => slots.all fun c =>
    (support r (a,b,c,4) &&& 11) != 11

def correction (r : ℕ) (w : ℕ → ℕ) := (((flags r).map tag).map w).sum

def ranks : ℕ :=
  54866101272745744890551164673834404095285947483587735777000391441999528320523610784356968222412281158

def localCount (r : ℕ) (a b c : Fin 4) :=
  ((localFlags r a.val b.val c.val).map (fun t => EfPath.hit t.1 t.2.1 t.2.2)).sum

def isolated (r : ℕ) : Prop :=
  ∀ a b c : Fin 4, localCount r a b c =
    if a = 0 ∧ b = 1 ∧ c = 2 then 1 else if a = 0 ∧ b = 2 ∧ c = 1 then 2 else 0

set_option maxHeartbeats 4000000 in
lemma single : isolated ranks := by
  unfold isolated
  intro a
  fin_cases a <;> decide +kernel

def twice (l : List ℕ) := l.flatMap fun i => [i,i]

def half : List ℕ := [0,0,0,0,0,0,0,0,0,1,1,1,2,2,2,5,5,8,8,9,10,10,10,11]

lemma paired (l : List ℕ) (w : ℕ → ℕ) : ((twice l).map w).sum = 2*(l.map w).sum := by
  induction l with
  | nil => simp [twice]
  | cons x l ih =>
    unfold twice at *
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,ih]
    omega

set_option maxHeartbeats 3500000 in
lemma even (w : ℕ → ℕ) : correction ranks w = 2*(half.map w).sum := by
  let T := (flags ranks).map tag
  have e : List.insertionSort (· ≤ ·) T = twice half := by
    unfold T
    decide +kernel
  have p := List.perm_insertionSort (· ≤ ·) T
  rw [e] at p
  exact ((p.map w).sum_eq).symm.trans (paired half w)

end EfCorrection

open EfCorrection in
theorem ef1_four_invariant_correction :
    ∃ r : ℕ, EfPath.allFail (r,r) = true ∧ unavailable r = true ∧ isolated r ∧
      ∀ w : ℕ → ℕ, (count r + correction r w) % 2 = 1 := by
  refine ⟨ranks,by decide +kernel,by decide +kernel,single,?_⟩
  intro w
  rw [even, show count ranks = 1 by decide +kernel]
  omega
