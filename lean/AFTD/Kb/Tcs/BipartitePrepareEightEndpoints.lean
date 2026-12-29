import AFTD.Prelude
import AFTD.Kb.Tcs.NotBipartiteRectangleThreeStep

/-!
# bipartite_prepare_eight_endpoints

Topic: graphs   Node: 7c46cefc2f72

Provenance: helper lemma. Finite check in the eight-cycle obstruction to a prepared three-edge exchange for OP-3897. Experiment 88458.

The first endpoint of a diagonal filling an old hole must be one of the sixteen listed true cells on rows zero through three.
-/

namespace EightCycleTrap

open Finset

def A : Fin 6 → Fin 8 → Bool :=
  ![![false,false,true,true,true,true,false,false],
    ![true,false,false,true,true,false,true,false],
    ![true,true,false,false,false,false,true,true],
    ![false,true,true,false,false,true,false,true],
    ![true,false,false,true,true,false,false,true],
    ![false,true,true,false,false,true,true,false]]

abbrev Cell := Fin 6 × Fin 8
abbrev T := {x : Cell // A x.1 x.2 = true}

def raw : Fin 6 → Fin 8 → Cell :=
  ![![(1,0),(1,0),(2,0),(3,7),(5,6),(1,0),(1,0),(1,0)],
    ![(0,5),(1,0),(1,0),(3,1),(2,1),(1,0),(4,7),(1,0)],
    ![(0,2),(1,4),(1,0),(1,0),(1,0),(1,0),(3,2),(5,5)],
    ![(1,0),(1,3),(2,6),(1,0),(1,0),(4,4),(1,0),(0,3)],
    ![(5,1),(1,0),(1,0),(5,2),(3,5),(1,0),(1,0),(1,6)],
    ![(1,0),(4,0),(4,3),(1,0),(1,0),(2,7),(0,4),(1,0)]]

def weight : Fin 6 → Fin 8 → ℕ :=
  ![![2,0,0,0,0,0,1,1],
    ![0,2,0,0,0,1,0,1],
    ![0,0,2,0,1,1,0,0],
    ![0,0,0,2,1,0,1,0],
    ![0,1,1,0,0,1,1,0],
    ![1,0,0,1,1,0,0,1]]

def w (z : Cell) := weight z.1 z.2
def H : Finset Cell := {(0,1),(1,2),(2,3),(3,0)}

theorem good : ∀ i j, A (raw i j).1 (raw i j).2 = true := by decide +kernel
def P (x : T) : T := ⟨raw x.val.1 x.val.2, good _ _⟩
def lab (a b : T) : Cell := (a.val.1, b.val.2)
def target (R : T → T) (a : T) := lab a (R a)
def occ (S : Finset T) (R : T → T) (z : Cell) := (S.filter fun a => target R a = z).card
def miss (Q : T → T) := univ.filter fun z : Cell => A z.1 z.2 = false ∧ occ univ Q z = 0
def ok (a b : T) : Bool := !A a.val.1 b.val.2 && !A b.val.1 a.val.2
def old (a b : T) : Bool := ok a b && (w (lab a b) > 0) && (w (lab b a) > 0)

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem paired : ∀ a : T, P (P a) = a ∧ A a.val.1 (P a).val.2 = false :=
  by decide +kernel
theorem weights : ∀ z, occ univ P z = w z := by decide +kernel
theorem orig : miss P = H := by decide +kernel
theorem four : H.card = 4 := by decide +kernel

def localOld (a b p c q r x : T) :=
  if x = a then p else if x = p then a else if x = b then q else if x = q then b
  else if x = c then r else c

def lost (U : Finset T) (R Q : T → T) : Finset Cell :=
  (H ∪ U.image (target R)).filter fun z =>
    A z.1 z.2 = false ∧ w z ≤ occ U R z ∧ occ U Q z = 0

def pass (a b p c q r : T) : Bool :=
  let U : Finset T := {a,b,p,c,q,r}
  let R := localOld a b p c q r
  let Q := ThreeFlipTrap.splice R a b c
  decide ((∀ x ∈ U, occ U R (target R x) ≤ w (target R x)) →
    4 ≤ (lost U R Q).card)

end EightCycleTrap

set_option synthInstance.maxSize 8000 in
theorem bipartite_prepare_eight_endpoints : ∀ a b : EightCycleTrap.T, EightCycleTrap.lab a b ∈ EightCycleTrap.H →
    a.val = (0,3) ∨ a.val = (0,4) ∨ a.val = (0,2) ∨ a.val = (0,5) ∨ a.val = (1,0) ∨ a.val = (1,3) ∨ a.val = (1,4) ∨ a.val = (1,6) ∨ a.val = (2,0) ∨ a.val = (2,1) ∨ a.val = (2,6) ∨ a.val = (2,7) ∨ a.val = (3,1) ∨ a.val = (3,2) ∨ a.val = (3,5) ∨ a.val = (3,7) := by decide +kernel
