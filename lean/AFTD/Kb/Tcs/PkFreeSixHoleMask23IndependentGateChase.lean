import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_hole_mask23_independent_gate_chase

Topic: graphs   Node: 52ebf030d3b4

Provenance: helper lemma. Pursuit step for OP-606, arXiv:2610.36290, Conjecture 1.1. Experiment 46265.

In a finite graph with no induced six-vertex path, fix an induced six-cycle and a vertex outside its closed neighborhood whose neighbors all touch the cycle. Suppose three pairwise nonadjacent neighbors have exactly the three respective antipodal pairs as their cycle contacts, and a fourth neighbor has exactly sites 0, 1, 2, 4 as its cycle contacts and is nonadjacent to all three. Then three cops located on the three pure neighbors can capture a robber located on the fourth neighbor.
-/

open Op606Tableau

namespace Mask23Chase

def Singleton {V : Type*} (G : SimpleGraph V) (x : Nat → V) : Prop :=
  ∀ z, G.Adj (x 6) z → ∃ j : Fin 6, G.Adj z (x j.val)

theorem singleton_extend {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n : Nat}
    (h : Singleton G x) (hn : 6<n) (y : V) : Singleton G (Function.update x n y) := by
  have small (i : Nat) (le : i≤6) : Function.update x n y i=x i :=
    Function.update_of_ne (by omega) ..
  intro z e
  rw [small 6 (by omega)] at e
  obtain ⟨j,hj⟩ := h z e
  exact ⟨j,by rw [small j.val (by have:=j.isLt; omega)]; exact hj⟩

def bad (m : Mem) (u : Nat) : Bool :=
  see m 6 u true && decide (∀ j : Fin 6, m u j.val=some false)

theorem bad_false {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m u}
    (s : Singleton G x) (h : Real G x n m) (hit : bad m u=true) : False := by
  simp only [bad, Bool.and_eq_true, decide_eq_true_eq] at hit
  obtain ⟨j,hj⟩ := s _ (h.edge hit.1)
  exact h.nonedge (by simpa [see] using hit.2 j) hj

inductive Cert where
  | branch (i j : Nat) (yes no : Cert)
  | path (a b c d e f : Nat)
  | type (i : Nat)
  | next (dest : Three) (child : Cert)

def check (t : Cert) (m : Mem) (n : Nat) (c : Three) (r : Nat) : Bool :=
  match t with
  | .path a b c d e f => pathOK m a b c d e f
  | .type i => bad m i
  | .branch i j yes no => decide (i<n ∧ j<n) && check yes (put m i j true) n c r &&
      check no (put m i j false) n c r
  | .next d k => decide (r<n) && small n d && legal m c d && touches m d r &&
      check k (after m n r d) (n+1) d n

theorem sound (t : Cert) {V : Type*} {G : SimpleGraph V} {x : Nat → V} {m n c r}
    (hn : 6<n) (hp : IsPkFree G 6) (s : Singleton G x) (h : Real G x n m) (l : Lost G x c r)
    (ok : check t m n c r=true) : False := by
  induction t generalizing x m n c r with
  | path => exact path_false hp h ok
  | type => exact bad_false s h ok
  | branch i j yes no ihY ihN =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases e : G.Adj (x i) (x j)
    · exact ihY hn s (h.set ok.1.1.1 ok.1.1.2 (by simp [e])) l ok.1.2
    · exact ihN hn s (h.set ok.1.1.1 ok.1.1.2 (by simp [e])) l ok.2
  | next d k ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨y,h',l'⟩:=advance h ok.1.1.1.1 ok.1.1.1.2 l ok.1.1.2 ok.1.2
    exact ih (by omega) (singleton_extend s hn y) h' l' ok.2

def mask (i : Nat) : Nat := if i=7 then 9 else if i=8 then 18 else if i=9 then 36 else 23

def baseEdge (i j : Nat) : Bool :=
  let a:=min i j
  let b:=max i j
  if a=b then false
  else if b<6 then decide (b=a+1 ∨ (a=0 ∧ b=5))
  else if a<6 then if b=6 then false else (mask b).testBit a
  else if a=6 then true else false

def initial : Mem := fun i j =>
  if i<11 ∧ j<11 then some (baseEdge i j) else none

end Mask23Chase

namespace Mask23Chase
def sub0 : Cert := (.branch 16 8 (.branch 16 10 (.path 3 13 0 10 16 8) (.path 8 16 15 13 0 10)) (.branch 16 1 (.path 8 1 16 15 13 3) (.path 8 1 0 13 15 16)))
def sub1 : Cert := (.branch 15 2 (.branch 15 6 (.branch 15 4 (.path 7 0 1 2 15 4) (.branch 15 13 (.branch 15 3 (.branch 15 11 (.branch 15 9 (.path 1 0 7 3 15 9) (.path 0 1 11 15 6 9)) (.path 0 1 11 4 3 15)) (.branch 15 8 (.path 3 7 0 1 8 15) (.branch 15 12 (.branch 15 10 (.path 1 10 15 12 7 3) (.next ⟨0,3,13⟩ sub0)) (.path 12 0 1 8 6 15)))) (.path 4 13 0 1 2 15))) (.path 6 7 0 1 2 15)) (.path 2 1 0 7 14 15))
def sub2 : Cert := (.branch 14 8 (.branch 14 7 (.branch 14 9 (.branch 14 0 (.branch 14 6 (.path 3 2 1 0 14 6) (.branch 14 11 (.path 3 2 11 14 8 6) (.path 11 1 0 14 9 6))) (.next ⟨1,7,0⟩ sub1)) (.path 7 14 8 1 2 9)) (.path 7 3 2 1 8 14)) (.path 8 1 2 3 13 14))
def sub3 : Cert := (.branch 16 6 (.branch 16 5 (.path 2 1 0 5 16 6) (.branch 16 4 (.path 2 1 0 5 4 16) (.branch 16 3 (.path 5 0 1 2 3 16) (.type 16)))) (.branch 16 9 (.path 1 0 15 16 9 6) (.branch 16 7 (.path 9 2 1 0 7 16) (.path 9 6 7 0 15 16))))
def sub4 : Cert := (.branch 15 8 (.branch 15 9 (.path 7 11 1 8 15 9) (.branch 15 3 (.branch 15 2 (.branch 15 0 (.branch 15 6 (.path 11 1 0 15 6 9) (.next ⟨0,1,2⟩ sub3)) (.path 0 7 11 2 15 8)) (.branch 15 6 (.branch 15 0 (.path 11 1 0 15 6 9) (.path 0 1 2 3 15 6)) (.path 11 2 3 15 8 6))) (.path 3 7 11 1 8 15))) (.path 8 1 11 7 14 15))
def sub5 : Cert := (.branch 14 4 (.branch 14 9 (.path 0 1 8 4 14 9) (.branch 14 7 (.branch 14 6 (.branch 14 11 (.path 0 1 11 14 6 9) (.path 0 1 11 4 14 6)) (.branch 14 11 (.path 9 6 8 1 11 14) (.next ⟨7,11,1⟩ sub4))) (.path 7 0 1 8 4 14))) (.path 4 8 1 0 13 14))
def sub6 : Cert := (.branch 13 6 (.branch 13 3 (.branch 13 0 (.branch 13 4 (.branch 13 7 (.path 2 1 8 4 13 7) (.branch 13 10 (.path 7 3 13 10 1 8) (.next ⟨2,3,1⟩ sub2))) (.next ⟨0,1,8⟩ sub5)) (.path 0 1 2 3 13 6)) (.path 3 2 1 8 6 13)) (.path 6 8 1 2 12 13))
def sub7 : Cert := (.branch 16 7 (.branch 16 6 (.branch 16 0 (.path 3 2 1 0 16 6) (.branch 16 4 (.path 0 1 2 3 4 16) (.branch 16 5 (.path 3 2 1 0 5 16) (.type 16)))) (.path 2 1 15 16 7 6)) (.branch 16 6 (.path 1 2 3 7 6 16) (.branch 16 8 (.path 7 3 2 1 8 16) (.path 7 6 8 1 15 16))))
def sub8 : Cert := (.branch 15 8 (.path 7 11 2 14 15 8) (.branch 15 6 (.branch 15 3 (.path 11 2 3 15 6 8) (.branch 15 1 (.path 3 7 11 1 15 14) (.path 1 2 3 7 6 15))) (.branch 15 1 (.branch 15 3 (.next ⟨3,1,2⟩ sub7) (.path 6 7 3 2 1 15)) (.path 1 11 7 6 14 15))))
def sub9 : Cert := (.branch 14 6 (.branch 14 3 (.branch 14 4 (.branch 14 9 (.path 1 11 7 3 14 9) (.path 1 11 4 14 6 9)) (.path 1 11 4 3 14 6)) (.branch 14 2 (.branch 14 8 (.path 3 7 11 1 8 14) (.next ⟨7,2,11⟩ sub8)) (.path 1 2 3 7 6 14))) (.path 6 7 11 1 13 14))
def sub10 : Cert := (.branch 16 8 (.branch 16 6 (.branch 16 3 (.path 0 5 4 3 16 6) (.branch 16 1 (.path 3 4 5 0 1 16) (.branch 16 2 (.path 4 5 0 1 2 16) (.type 16)))) (.path 5 0 15 16 8 6)) (.branch 16 6 (.path 0 5 4 8 6 16) (.branch 16 7 (.path 8 4 5 0 7 16) (.path 8 6 7 0 15 16))))
def sub11 : Cert := (.branch 15 3 (.branch 15 8 (.path 5 11 7 3 15 8) (.branch 15 1 (.branch 15 9 (.branch 15 6 (.branch 15 2 (.path 5 11 2 15 6 8) (.path 5 11 2 3 15 6)) (.branch 15 4 (.branch 15 0 (.next ⟨0,4,5⟩ sub10) (.path 6 7 0 1 15 4)) (.path 4 11 1 15 9 6))) (.path 9 5 11 1 15 3)) (.path 8 1 11 7 3 15))) (.branch 15 0 (.branch 15 9 (.path 3 7 11 5 9 15) (.path 3 7 0 15 14 9)) (.path 3 7 0 5 14 15)))
def sub12 : Cert := (.branch 14 6 (.branch 14 2 (.branch 14 11 (.branch 14 5 (.branch 14 9 (.branch 14 3 (.path 1 0 7 3 14 9) (.next ⟨7,11,5⟩ sub11)) (.path 0 1 11 14 6 9)) (.path 5 0 1 2 14 6)) (.path 6 14 13 0 1 11)) (.path 2 1 0 7 6 14)) (.branch 14 9 (.path 1 0 7 6 9 14) (.path 9 6 7 0 13 14)))
def sub13 : Cert := (.branch 13 8 (.branch 13 3 (.branch 13 2 (.branch 13 0 (.branch 13 9 (.branch 13 1 (.next ⟨7,1,11⟩ sub9) (.path 11 1 0 13 9 6)) (.branch 13 1 (.path 1 13 3 7 6 9) (.next ⟨7,1,0⟩ sub12))) (.path 0 7 6 8 13 2)) (.path 11 2 3 13 8 6)) (.path 3 7 6 8 13 12)) (.path 8 6 7 11 12 13))
def sub14 : Cert := (.branch 12 9 (.branch 12 0 (.branch 12 3 (.path 6 8 1 0 12 3) (.branch 12 7 (.branch 12 2 (.branch 12 10 (.path 3 7 12 10 1 8) (.next ⟨1,2,8⟩ sub6)) (.path 8 1 2 3 7 12)) (.next ⟨6,11,7⟩ sub13))) (.path 0 1 8 6 9 12)) (.path 9 6 8 1 11 12))
def sub15 : Cert := (.branch 18 12 (.branch 18 2 (.path 0 12 18 2 16 8) (.path 0 12 18 17 16 2)) (.branch 18 5 (.path 12 0 5 18 17 8) (.path 12 0 5 16 17 18)))
def sub16 : Cert := (.branch 18 1 (.branch 18 7 (.path 5 14 2 1 18 7) (.branch 18 6 (.branch 18 4 (.branch 18 13 (.branch 18 0 (.path 7 0 18 13 14 2) (.branch 18 3 (.branch 18 12 (.branch 18 8 (.path 5 0 7 3 18 8) (.path 5 0 12 18 6 8)) (.path 5 0 12 3 18 6)) (.path 0 1 18 4 3 14))) (.path 5 13 1 18 6 7)) (.path 4 5 14 2 1 18)) (.path 7 6 14 2 1 18))) (.path 1 2 14 5 17 18))
def sub17 : Cert := (.branch 17 7 (.branch 17 4 (.path 2 1 0 7 17 4) (.branch 17 8 (.branch 17 3 (.branch 17 6 (.path 0 1 2 3 17 6) (.branch 17 12 (.path 2 1 12 17 7 6) (.path 0 12 3 17 8 6))) (.branch 17 5 (.path 3 2 1 0 5 17) (.branch 17 6 (.type 17) (.branch 17 12 (.path 5 0 12 17 8 6) (.next ⟨16,0,8⟩ sub15))))) (.path 4 8 1 0 7 17))) (.branch 17 9 (.path 7 0 1 2 9 17) (.branch 17 6 (.path 2 1 0 7 6 17) (.branch 17 14 (.path 7 0 1 2 14 17) (.branch 17 12 (.branch 17 8 (.branch 17 5 (.next ⟨14,5,2⟩ sub16) (.path 9 5 0 1 8 17)) (.path 8 6 7 0 12 17)) (.path 0 12 14 2 16 17))))))
def sub18 : Cert := (.branch 16 7 (.branch 16 8 (.branch 16 2 (.branch 16 3 (.branch 16 5 (.next ⟨2,0,1⟩ sub17) (.path 5 0 12 3 16 8)) (.path 0 12 3 2 16 8)) (.path 0 7 16 8 14 2)) (.path 8 14 12 0 7 16)) (.branch 16 8 (.path 7 0 12 14 8 16) (.branch 16 3 (.path 0 12 3 16 15 8) (.branch 16 1 (.path 14 3 7 0 1 16) (.path 1 12 3 7 15 16)))))
def sub19 : Cert := (.branch 15 7 (.branch 15 4 (.path 2 1 0 7 15 4) (.branch 15 8 (.branch 15 3 (.branch 15 6 (.path 0 1 2 3 15 6) (.branch 15 12 (.path 2 1 12 15 7 6) (.path 0 12 3 15 8 6))) (.branch 15 5 (.path 3 2 1 0 5 15) (.branch 15 6 (.type 15) (.branch 15 12 (.path 5 0 12 15 8 6) (.next ⟨14,0,12⟩ sub18))))) (.path 4 8 1 0 7 15))) (.path 7 0 1 2 14 15))
def sub20 : Cert := (.branch 18 9 (.branch 18 4 (.path 0 1 2 9 18 4) (.branch 18 6 (.branch 18 3 (.path 0 1 2 3 18 6) (.branch 18 5 (.path 3 2 1 0 5 18) (.type 18))) (.path 1 0 17 18 9 6))) (.branch 18 7 (.path 9 2 1 0 7 18) (.branch 18 6 (.path 2 1 0 7 6 18) (.path 9 6 7 0 17 18))))
def sub21 : Cert := (.branch 17 8 (.branch 17 7 (.path 7 17 8 1 12 9) (.branch 17 3 (.branch 17 0 (.branch 17 2 (.branch 17 6 (.path 12 1 2 17 6 7) (.next ⟨0,2,1⟩ sub20)) (.path 2 9 12 0 17 8)) (.branch 17 6 (.branch 17 2 (.path 2 17 6 7 0 12) (.path 0 1 2 3 17 6)) (.path 0 12 3 17 8 6))) (.path 7 3 12 1 8 17))) (.branch 17 5 (.path 8 1 12 9 5 17) (.branch 17 0 (.path 9 5 0 17 16 8) (.path 9 5 0 1 16 17))))
def sub22 : Cert := (.branch 17 7 (.path 7 17 16 1 12 9) (.branch 17 3 (.branch 17 5 (.branch 17 8 (.branch 17 0 (.branch 17 2 (.branch 17 6 (.path 12 1 2 17 6 7) (.next ⟨0,2,1⟩ sub20)) (.path 2 9 12 0 17 8)) (.branch 17 6 (.branch 17 2 (.path 2 17 6 7 0 12) (.path 0 1 2 3 17 6)) (.path 0 12 3 17 8 6))) (.path 8 1 12 3 17 5)) (.path 5 9 12 1 16 17)) (.path 7 3 12 1 16 17)))
def sub23 : Cert := (.branch 16 1 (.branch 16 3 (.path 9 5 0 1 16 3) (.branch 16 6 (.branch 16 7 (.branch 16 2 (.branch 16 12 (.branch 16 8 (.path 0 5 9 2 16 8) (.path 5 0 12 16 6 8)) (.path 5 0 12 3 2 16)) (.path 2 9 5 0 7 16)) (.branch 16 8 (.next ⟨1,9,12⟩ sub21) (.branch 16 12 (.path 5 0 12 16 6 8) (.next ⟨1,9,12⟩ sub22)))) (.path 6 9 5 0 1 16))) (.path 1 0 5 9 15 16))
def sub24 : Cert := (.branch 15 8 (.branch 15 9 (.next ⟨0,5,9⟩ sub23) (.path 9 5 0 1 8 15)) (.path 8 1 0 5 14 15))
def sub25 : Cert := (.branch 14 6 (.branch 14 2 (.branch 14 4 (.path 7 0 1 2 14 4) (.branch 14 5 (.branch 14 12 (.branch 14 8 (.branch 14 3 (.next ⟨2,0,1⟩ sub19) (.path 3 7 0 1 8 14)) (.next ⟨1,0,5⟩ sub24)) (.path 2 14 6 7 0 12)) (.path 4 5 0 1 2 14))) (.path 2 1 0 7 6 14)) (.path 6 7 0 1 13 14))
def sub26 : Cert := (.branch 17 6 (.branch 17 8 (.branch 17 3 (.path 3 17 8 1 0 5) (.branch 17 2 (.path 5 0 1 2 17 6) (.branch 17 4 (.path 0 1 2 3 4 17) (.type 17)))) (.path 5 0 1 8 6 17)) (.branch 17 8 (.path 0 5 16 17 8 6) (.branch 17 9 (.path 8 1 0 5 9 17) (.path 9 6 8 1 16 17))))
def sub27 : Cert := (.branch 16 8 (.path 8 16 15 0 12 9) (.branch 16 6 (.branch 16 5 (.path 12 0 5 16 6 8) (.branch 16 1 (.path 5 9 12 1 16 15) (.path 5 0 1 8 6 16))) (.branch 16 1 (.branch 16 5 (.next ⟨0,5,1⟩ sub26) (.path 6 9 5 0 1 16)) (.path 12 1 8 6 15 16))))
def sub28 : Cert := (.branch 15 6 (.branch 15 5 (.branch 15 7 (.path 1 12 9 5 15 7) (.branch 15 4 (.path 1 12 4 15 6 7) (.path 1 12 4 5 15 6))) (.branch 15 8 (.path 5 9 12 1 8 15) (.branch 15 0 (.next ⟨0,9,12⟩ sub27) (.path 5 0 1 8 6 15)))) (.path 6 9 12 1 14 15))
def sub29 : Cert := (.branch 14 7 (.branch 14 1 (.next ⟨1,12,9⟩ sub28) (.path 1 12 9 6 7 14)) (.path 7 6 9 12 13 14))
def sub30 : Cert := (.branch 13 8 (.branch 13 5 (.branch 13 2 (.path 2 13 5 0 7 6) (.branch 13 9 (.branch 13 1 (.next ⟨1,7,0⟩ sub25) (.path 7 0 1 2 9 13)) (.next ⟨12,9,6⟩ sub29))) (.path 5 0 7 6 8 13)) (.path 8 6 7 0 12 13))
def sub31 : Cert := (.branch 18 6 (.branch 18 7 (.branch 18 2 (.path 2 18 7 0 5 4) (.branch 18 3 (.path 0 5 4 3 18 6) (.branch 18 1 (.path 3 4 5 0 1 18) (.type 18)))) (.path 4 5 0 7 6 18)) (.branch 18 8 (.path 5 0 17 18 8 6) (.branch 18 7 (.path 8 4 5 0 7 18) (.path 8 6 7 0 17 18))))
def sub32 : Cert := (.branch 17 7 (.path 7 17 16 5 13 8) (.branch 17 6 (.branch 17 4 (.path 13 5 4 17 6 7) (.branch 17 2 (.path 2 17 6 8 4 5) (.path 4 8 13 2 16 17))) (.branch 17 0 (.next ⟨0,4,5⟩ sub31) (.path 13 0 7 6 16 17))))
def sub33 : Cert := (.branch 16 6 (.branch 16 4 (.branch 16 9 (.path 0 13 8 4 16 9) (.branch 16 3 (.path 0 13 3 16 6 9) (.path 0 13 3 4 16 6))) (.branch 16 7 (.path 4 8 13 0 7 16) (.branch 16 2 (.branch 16 5 (.next ⟨5,8,13⟩ sub32) (.path 2 16 6 7 0 5)) (.path 2 13 0 7 6 16)))) (.path 6 8 13 0 15 16))
def sub34 : Cert := (.branch 18 8 (.branch 18 6 (.branch 18 3 (.path 0 5 4 3 18 6) (.branch 18 2 (.path 0 5 4 3 2 18) (.branch 18 1 (.path 3 4 5 0 1 18) (.type 18)))) (.path 5 0 17 18 8 6)) (.branch 18 6 (.path 0 5 4 8 6 18) (.branch 18 7 (.path 8 4 5 0 7 18) (.path 8 6 7 0 17 18))))
def sub35 : Cert := (.branch 17 1 (.branch 17 7 (.path 5 13 8 1 17 7) (.branch 17 9 (.branch 17 6 (.branch 17 4 (.path 13 5 4 17 6 7) (.branch 17 15 (.path 9 17 15 4 8 13) (.path 13 5 15 1 17 6))) (.branch 17 0 (.next ⟨0,5,4⟩ sub34) (.path 13 0 1 17 9 6))) (.path 9 5 13 8 1 17))) (.branch 17 4 (.branch 17 9 (.path 1 8 13 5 9 17) (.path 1 8 4 17 16 9)) (.path 1 8 4 5 16 17)))
def sub36 : Cert := (.branch 16 6 (.branch 16 9 (.branch 16 4 (.path 0 1 8 4 16 9) (.branch 16 5 (.next ⟨5,13,8⟩ sub35) (.path 5 0 1 8 6 16))) (.path 0 1 15 16 6 9)) (.branch 16 9 (.path 0 1 8 6 9 16) (.path 9 6 8 1 15 16)))
def sub37 : Cert := (.branch 15 9 (.branch 15 0 (.next ⟨0,8,13⟩ sub33) (.path 0 13 8 6 9 15)) (.branch 15 0 (.path 9 6 8 13 0 15) (.branch 15 7 (.branch 15 2 (.branch 15 4 (.branch 15 5 (.branch 15 1 (.next ⟨0,8,1⟩ sub36) (.path 6 8 1 0 5 15)) (.path 5 13 2 15 7 6)) (.path 2 15 7 6 8 4)) (.path 9 2 13 0 7 15)) (.path 0 7 6 9 14 15))))
def sub38 : Cert := (.branch 14 9 (.next ⟨13,6,8⟩ sub37) (.path 9 6 7 0 13 14))
def sub39 : Cert := (.branch 17 6 (.branch 17 3 (.path 0 1 2 3 17 6) (.branch 17 4 (.path 0 1 2 3 4 17) (.branch 17 5 (.path 3 2 1 0 5 17) (.type 17)))) (.branch 17 9 (.path 1 0 16 17 9 6) (.branch 17 7 (.path 9 2 1 0 7 17) (.path 9 6 7 0 16 17))))
def sub40 : Cert := (.branch 18 6 (.branch 18 0 (.path 3 2 1 0 18 6) (.branch 18 4 (.path 0 1 2 3 4 18) (.branch 18 5 (.path 3 2 1 0 5 18) (.type 18)))) (.branch 18 8 (.path 2 3 17 18 8 6) (.branch 18 7 (.path 8 1 2 3 7 18) (.path 7 6 8 1 17 18))))
def sub41 : Cert := (.branch 17 8 (.path 7 14 2 16 17 8) (.branch 17 6 (.branch 17 3 (.path 14 2 3 17 6 8) (.branch 17 1 (.path 3 7 14 1 17 16) (.path 1 2 3 7 6 17))) (.branch 17 1 (.branch 17 3 (.next ⟨1,3,2⟩ sub40) (.path 6 7 3 2 1 17)) (.path 1 14 7 6 16 17))))
def sub42 : Cert := (.branch 16 8 (.branch 16 9 (.path 7 14 1 8 16 9) (.branch 16 3 (.branch 16 6 (.branch 16 0 (.path 14 1 0 16 6 9) (.branch 16 2 (.path 0 7 14 2 16 8) (.path 0 1 2 3 16 6))) (.branch 16 2 (.branch 16 0 (.next ⟨1,2,0⟩ sub39) (.path 6 7 0 1 2 16)) (.path 14 2 3 16 8 6))) (.path 3 7 14 1 8 16))) (.branch 16 3 (.path 8 1 14 7 3 16) (.branch 16 6 (.branch 16 2 (.next ⟨2,7,14⟩ sub41) (.path 1 2 3 7 6 16)) (.branch 16 9 (.path 1 14 7 6 9 16) (.branch 16 4 (.path 9 6 7 3 4 16) (.path 6 8 4 3 15 16))))))
def sub43 : Cert := (.branch 15 9 (.branch 15 3 (.branch 15 1 (.next ⟨1,14,7⟩ sub42) (.path 1 8 4 3 15 9)) (.path 3 4 8 6 9 15)) (.path 9 6 8 4 14 15))
def sub44 : Cert := (.branch 17 5 (.path 5 17 16 15 1 10) (.branch 17 8 (.branch 17 9 (.path 5 9 17 8 1 10) (.path 1 8 17 16 9 5)) (.branch 17 2 (.path 10 2 17 16 15 8) (.branch 17 6 (.branch 17 0 (.branch 17 9 (.branch 17 4 (.path 2 1 15 4 17 6) (.path 4 8 1 0 17 9)) (.path 8 1 2 9 16 17)) (.path 5 0 1 8 6 17)) (.path 2 1 8 6 16 17)))))
def sub45 : Cert := (.branch 17 2 (.branch 17 10 (.branch 17 5 (.path 8 15 9 5 17 10) (.path 5 9 15 16 17 10)) (.path 10 2 17 16 15 8)) (.branch 17 10 (.path 8 15 9 2 10 17) (.path 10 2 9 15 16 17)))
def sub46 : Cert := (.branch 17 7 (.branch 17 5 (.path 1 10 4 5 17 7) (.path 5 4 10 16 17 7)) (.branch 17 3 (.path 1 10 16 17 3 7) (.path 7 3 4 10 16 17)))
def sub47 : Cert := (.branch 16 6 (.branch 16 3 (.branch 16 0 (.branch 16 5 (.path 8 1 2 3 16 5) (.branch 16 9 (.branch 16 4 (.branch 16 7 (.path 2 1 8 4 16 7) (.branch 16 10 (.path 7 3 16 10 1 8) (.next ⟨1,15,10⟩ sub44))) (.path 4 8 1 0 16 9)) (.branch 16 10 (.branch 16 7 (.path 5 9 2 10 16 7) (.path 7 3 16 10 1 8)) (.next ⟨8,15,9⟩ sub45)))) (.path 0 1 2 3 16 6)) (.path 3 2 1 8 6 16)) (.branch 16 7 (.path 2 1 8 6 7 16) (.branch 16 3 (.path 6 8 1 2 3 16) (.branch 16 10 (.branch 16 5 (.path 5 16 10 2 3 7) (.branch 16 9 (.path 5 9 16 10 1 8) (.branch 16 0 (.path 6 9 2 1 0 16) (.branch 16 4 (.path 0 1 2 3 4 16) (.next ⟨1,4,10⟩ sub46))))) (.path 6 10 2 3 15 16)))))
def sub48 : Cert := (.branch 16 9 (.branch 16 13 (.branch 16 0 (.branch 16 7 (.path 7 16 9 2 1 8) (.branch 16 5 (.branch 16 6 (.path 2 1 8 6 16 5) (.branch 16 3 (.path 6 8 1 0 16 3) (.branch 16 10 (.path 5 16 10 2 3 7) (.path 5 16 15 1 10 6)))) (.path 2 1 15 16 13 5))) (.path 0 1 2 9 16 13)) (.path 13 8 1 2 9 16)) (.branch 16 13 (.path 9 2 1 8 13 16) (.branch 16 5 (.path 8 1 2 9 5 16) (.branch 16 4 (.path 1 2 9 5 4 16) (.branch 16 10 (.branch 16 7 (.path 5 9 2 10 16 7) (.branch 16 3 (.path 7 3 16 10 1 8) (.next ⟨1,4,10⟩ sub46))) (.path 5 13 10 1 15 16))))))
def sub49 : Cert := (.branch 15 8 (.branch 15 0 (.branch 15 9 (.branch 15 3 (.branch 15 1 (.branch 15 5 (.path 6 10 2 3 15 5) (.branch 15 7 (.branch 15 4 (.next ⟨1,8,2⟩ sub47) (.path 5 4 10 1 15 7)) (.branch 15 4 (.next ⟨1,8,2⟩ sub47) (.branch 15 13 (.path 6 7 0 15 13 4) (.next ⟨1,8,2⟩ sub48))))) (.path 1 10 6 9 15 3)) (.path 3 2 10 0 15 8)) (.path 0 15 8 6 9 2)) (.path 0 10 2 14 15 8)) (.path 8 6 10 2 14 15))
def sub50 : Cert := (.branch 14 2 (.branch 14 7 (.branch 14 4 (.branch 14 0 (.path 0 14 2 9 6 8) (.branch 14 1 (.branch 14 3 (.path 9 6 8 1 14 3) (.next ⟨8,4,6⟩ sub43)) (.branch 14 5 (.path 6 8 1 0 5 14) (.branch 14 10 (.branch 14 3 (.path 3 14 10 0 5 9) (.path 3 7 14 10 1 8)) (.next ⟨10,6,2⟩ sub49))))) (.path 2 14 7 6 8 4)) (.path 2 14 13 8 6 7)) (.path 2 9 6 8 13 14))
def sub51 : Cert := (.branch 15 5 (.path 5 15 14 2 10 6) (.branch 15 8 (.branch 15 9 (.branch 15 3 (.branch 15 1 (.branch 15 4 (.next ⟨1,8,2⟩ sub47) (.branch 15 13 (.path 2 1 15 13 5 4) (.next ⟨1,8,2⟩ sub48))) (.path 1 10 6 9 15 3)) (.path 3 2 10 6 8 15)) (.path 5 9 2 14 15 8)) (.path 8 6 10 2 14 15)))
def sub52 : Cert := (.branch 14 2 (.branch 14 7 (.branch 14 4 (.branch 14 0 (.path 0 14 2 9 6 8) (.branch 14 1 (.branch 14 3 (.path 9 6 8 1 14 3) (.next ⟨8,4,6⟩ sub43)) (.branch 14 5 (.path 6 8 1 0 5 14) (.branch 14 10 (.branch 14 3 (.path 3 14 10 0 5 9) (.path 3 7 14 10 1 8)) (.next ⟨10,6,2⟩ sub51))))) (.path 2 14 7 6 8 4)) (.path 2 14 13 8 6 7)) (.path 2 9 6 8 13 14))
def sub53 : Cert := (.branch 13 3 (.branch 13 8 (.branch 13 10 (.branch 13 5 (.branch 13 1 (.path 1 13 3 7 6 9) (.branch 13 2 (.branch 13 0 (.branch 13 4 (.path 9 6 7 0 13 4) (.next ⟨0,7,6⟩ sub38)) (.path 6 7 0 1 2 13)) (.branch 13 0 (.path 6 9 2 1 0 13) (.branch 13 4 (.next ⟨6,8,9⟩ sub50) (.next ⟨6,8,9⟩ sub52))))) (.path 5 9 6 7 3 13)) (.path 10 6 7 3 13 12)) (.path 8 6 7 3 13 12)) (.path 3 7 6 9 12 13))
def sub54 : Cert := (.branch 12 4 (.branch 12 9 (.branch 12 0 (.branch 12 2 (.path 8 6 7 0 12 2) (.branch 12 3 (.branch 12 1 (.branch 12 5 (.path 7 6 8 1 12 5) (.next ⟨0,6,7⟩ sub30)) (.path 6 8 1 0 12 3)) (.branch 12 1 (.path 6 7 3 2 1 12) (.branch 12 10 (.branch 12 5 (.path 5 12 10 2 3 7) (.path 5 9 12 10 1 8)) (.next ⟨7,6,9⟩ sub53))))) (.path 0 7 6 8 4 12)) (.path 4 12 11 7 6 9)) (.path 4 8 6 7 11 12))
def sub55 : Cert := (.branch 12 7 (.branch 12 5 (.path 1 10 6 7 12 5) (.branch 12 9 (.path 1 10 11 12 9 5) (.path 5 9 6 7 12 11))) (.branch 12 3 (.path 1 10 6 7 3 12) (.path 3 7 6 10 11 12)))
def sub56 : Cert := (.branch 11 5 (.branch 11 1 (.branch 11 7 (.branch 11 3 (.path 9 6 8 1 11 3) (.branch 11 4 (.branch 11 2 (.branch 11 0 (.path 0 11 2 9 6 8) (.next ⟨8,1,6⟩ sub14)) (.path 6 9 2 1 11 4)) (.next ⟨7,8,6⟩ sub54))) (.path 7 6 8 1 11 5)) (.path 1 8 6 9 5 11)) (.branch 11 3 (.path 3 11 10 6 9 5) (.branch 11 1 (.path 5 9 6 8 1 11) (.branch 11 7 (.path 3 7 11 10 1 8) (.next ⟨10,1,6⟩ sub55)))))
def tree : Cert := (.next ⟨6,8,9⟩ sub56)

end Mask23Chase


namespace Mask23Chase
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem certified {V : Type*} {G : SimpleGraph V} {x : Nat → V}
    (hp : IsPkFree G 6) (single : Singleton G x) (real : Real G x 11 initial) :
    CopsCanWinFrom G 3 (fun i => x ((⟨7,8,9⟩ : Three).atSite i)) (x 10) := by
  by_contra lose
  exact sound tree (by decide) hp single real lose (by decide +kernel)
end Mask23Chase


namespace Mask23Chase

open Op606Tableau

def marks {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p0 p1 p2 y : V) (i : Nat) : V :=
  if h : i<6 then f ⟨i,h⟩ else if i=6 then r else if i=7 then p0 else
    if i=8 then p1 else if i=9 then p2 else y

theorem represent {V : Type*} (G : SimpleGraph V) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p0 p1 p2 y : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (rp0 : G.Adj r p0) (rp1 : G.Adj r p1) (rp2 : G.Adj r p2) (ry : G.Adj r y)
    (s0 : Op606Force.sign f p0 9) (s1 : Op606Force.sign f p1 18)
    (s2 : Op606Force.sign f p2 36) (sy : Op606Force.sign f y 23)
    (n01 : ¬G.Adj p0 p1) (n02 : ¬G.Adj p0 p2) (n12 : ¬G.Adj p1 p2)
    (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2) :
    Real G (marks f r p0 p1 p2 y) 11 initial := by
  classical
  simp only [Op606Force.sign] at s0 s1 s2 sy
  have fr (i : Fin 6) : ¬G.Adj r (f i) := (far i).2
  have rf (i : Fin 6) : ¬G.Adj (f i) r := fun e => fr i e.symm
  have s0' (i : Fin 6) : G.Adj (f i) p0 ↔ (9:Nat).testBit i.val=true := (G.adj_comm _ _).trans (s0 i)
  have s1' (i : Fin 6) : G.Adj (f i) p1 ↔ (18:Nat).testBit i.val=true := (G.adj_comm _ _).trans (s1 i)
  have s2' (i : Fin 6) : G.Adj (f i) p2 ↔ (36:Nat).testBit i.val=true := (G.adj_comm _ _).trans (s2 i)
  have sy' (i : Fin 6) : G.Adj (f i) y ↔ (23:Nat).testBit i.val=true := (G.adj_comm _ _).trans (sy i)
  have n10 : ¬G.Adj p1 p0 := fun e => n01 e.symm
  have n20 : ¬G.Adj p2 p0 := fun e => n02 e.symm
  have n21 : ¬G.Adj p2 p1 := fun e => n12 e.symm
  have n0y : ¬G.Adj p0 y := fun e => ny0 e.symm
  have n1y : ¬G.Adj p1 y := fun e => ny1 e.symm
  have n2y : ¬G.Adj p2 y := fun e => ny2 e.symm
  have all (i j : Fin 11) : G.Adj (marks f r p0 p1 p2 y i.val) (marks f r p0 p1 p2 y j.val) ↔
      baseEdge i.val j.val=true := by
    fin_cases i <;> fin_cases j <;>
      simp [marks,baseEdge,mask,f.map_rel_iff,SimpleGraph.cycleGraph_adj',fr,rf,
        rp0,rp1,rp2,ry,rp0.symm,rp1.symm,rp2.symm,ry.symm,
        s0,s1,s2,sy,s0',s1',s2',sy',n01,n02,n12,n10,n20,n21,ny0,ny1,ny2,n0y,n1y,n2y] <;>
      first | exact s0 _ | exact s1 _ | exact s2 _ | exact sy _ | exact s0' _ | exact s1' _ | exact s2' _ | exact sy' _ | decide
  intro i j b e
  unfold initial at e
  split at e
  next bounds =>
    obtain ⟨hi,hj⟩ := bounds
    cases Option.some.inj e
    exact ⟨hi,hj,all ⟨i,hi⟩ ⟨j,hj⟩⟩
  next => contradiction

end Mask23Chase

theorem pk_free_six_hole_mask23_independent_gate_chase {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p0 p1 p2 y : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (rp0 : G.Adj r p0) (rp1 : G.Adj r p1) (rp2 : G.Adj r p2) (ry : G.Adj r y)
    (s0 : Op606Force.sign f p0 9) (s1 : Op606Force.sign f p1 18)
    (s2 : Op606Force.sign f p2 36) (sy : Op606Force.sign f y 23)
    (n01 : ¬G.Adj p0 p1) (n02 : ¬G.Adj p0 p2) (n12 : ¬G.Adj p1 p2)
    (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2) :
    CopsCanWinFrom G 3 ![p0,p1,p2] y := by
  let x := Mask23Chase.marks f r p0 p1 p2 y
  have hsingle : Mask23Chase.Singleton G x := by
    intro z e
    have e' : G.Adj r z := by simpa [x,Mask23Chase.marks] using e
    obtain ⟨i,hi⟩ := single z e'
    exact ⟨i,by simpa [x,Mask23Chase.marks,i.isLt] using hi⟩
  have real := Mask23Chase.represent G f r p0 p1 p2 y far rp0 rp1 rp2 ry s0 s1 s2 sy
    n01 n02 n12 ny0 ny1 ny2
  have pos : (fun i : Fin 3 => x ((⟨7,8,9⟩ : Op606Tableau.Three).atSite i)) = ![p0,p1,p2] := by
    funext i
    fin_cases i <;> rfl
  have result := Mask23Chase.certified hp hsingle real
  rw [pos] at result
  simpa [x,Mask23Chase.marks] using result
