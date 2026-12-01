import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_hole_mask27_independent_gate_chase

Topic: graphs   Node: ec7d23ce8734

Provenance: helper lemma. Pursuit certificate for OP-606, arXiv:2610.36290, Conjecture 1.1. Experiments 46232, 46234 and independently replayed 46243.

In a graph with no induced six-vertex path, fix an induced six-cycle and a vertex outside its closed neighborhood whose neighbors all touch the cycle. Suppose three pairwise nonadjacent neighbors have exactly the three respective antipodal pairs as their cycle contacts, and a fourth neighbor has exactly sites 0, 1, 3, 4 as its cycle contacts and is nonadjacent to all three. Then three cops located on the three pure neighbors can capture a robber located on the fourth neighbor.
-/

open Op606Tableau

namespace IN1357Chase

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

def mask (i : Nat) : Nat := if i=7 then 9 else if i=8 then 18 else if i=9 then 36 else 27

def baseEdge (i j : Nat) : Bool :=
  let a:=min i j
  let b:=max i j
  if a=b then false
  else if b<6 then decide (b=a+1 ∨ (a=0 ∧ b=5))
  else if a<6 then if b=6 then false else (mask b).testBit a
  else if a=6 then true else false

def initial : Mem := fun i j =>
  if i<11 ∧ j<11 then some (baseEdge i j) else none

end IN1357Chase

namespace IN1357Chase
def tree : Cert := (.next ⟨7,8,6⟩ (.branch 11 9 (.branch 11 0 (.branch 11 4 (.branch 11 1 (.branch 11 3 (.branch 11 2 (.path 8 6 7 0 11 2) (.branch 11 5 (.path 7 6 8 1 11 5) (.next ⟨0,6,10⟩ (.branch 12 5 (.branch 12 7 (.branch 12 2 (.path 2 12 5 0 10 6) (.branch 12 1 (.branch 12 9 (.path 2 9 12 7 0 10) (.branch 12 3 (.branch 12 8 (.branch 12 4 (.path 6 9 2 1 12 4) (.next ⟨0,7,1⟩ (.branch 13 6 (.branch 13 2 (.branch 13 5 (.branch 13 8 (.branch 13 3 (.branch 13 4 (.path 7 0 1 2 13 4) (.branch 13 11 (.branch 13 9 (.path 1 0 7 3 13 9) (.path 0 1 12 13 6 9)) (.path 0 11 4 8 13 2))) (.path 3 7 0 1 8 13)) (.branch 13 11 (.branch 13 4 (.path 7 0 1 2 13 4) (.branch 13 9 (.branch 13 10 (.branch 13 3 (.path 0 1 8 4 3 13) (.next ⟨1,0,2⟩ (.branch 14 7 (.branch 14 9 (.branch 14 8 (.branch 14 10 (.branch 14 4 (.path 2 1 0 7 14 4) (.branch 14 5 (.branch 14 3 (.branch 14 6 (.path 0 1 2 3 14 6) (.branch 14 11 (.path 2 1 11 14 7 6) (.path 0 11 3 14 8 6))) (.path 3 2 1 0 5 14)) (.branch 14 3 (.path 5 0 1 2 3 14) (.branch 14 6 (.type 14) (.branch 14 11 (.path 5 0 11 14 8 6) (.branch 14 12 (.path 0 1 12 14 9 6) (.next ⟨0,1,9⟩ (.branch 15 2 (.branch 15 5 (.branch 15 7 (.branch 15 8 (.branch 15 11 (.branch 15 10 (.branch 15 12 (.path 0 1 12 15 14 9) (.branch 15 3 (.path 0 1 12 3 15 14) (.branch 15 4 (.path 0 1 12 3 4 15) (.branch 15 13 (.path 1 0 7 15 13 9) (.path 0 1 12 13 14 15))))) (.path 9 2 15 7 0 10)) (.path 0 11 9 2 15 8)) (.branch 15 6 (.branch 15 11 (.branch 15 4 (.branch 15 12 (.path 0 1 12 15 6 9) (.path 9 2 15 4 8 12)) (.path 4 8 1 0 7 15)) (.path 11 0 5 15 6 8)) (.path 6 8 1 0 5 15))) (.branch 15 6 (.branch 15 11 (.branch 15 12 (.path 0 1 12 15 6 9) (.branch 15 4 (.path 7 0 1 2 15 4) (.branch 15 8 (.path 0 7 12 8 15 2) (.branch 15 3 (.path 0 1 8 4 3 15) (.branch 15 10 (.path 9 2 15 10 0 7) (.branch 15 13 (.next ⟨0,2,9⟩ (.branch 16 1 (.branch 16 7 (.path 0 7 16 15 2 9) (.branch 16 3 (.branch 16 5 (.branch 16 6 (.branch 16 14 (.branch 16 8 (.branch 16 4 (.branch 16 13 (.path 7 0 1 16 13 9) (.path 7 0 1 16 15 13)) (.path 4 8 16 15 2 9)) (.branch 16 4 (.path 8 4 16 15 2 9) (.branch 16 11 (.branch 16 13 (.path 7 0 1 16 13 9) (.path 7 0 1 16 15 13)) (.path 0 11 3 16 6 8)))) (.path 0 1 16 6 9 14)) (.path 9 6 7 0 1 16)) (.path 9 5 0 1 16 3)) (.path 3 7 0 1 16 15))) (.branch 16 7 (.path 9 2 1 0 7 16) (.path 7 0 1 2 15 16)))) (.path 0 1 12 13 6 15))))))) (.path 2 15 6 7 0 11)) (.path 6 7 0 1 2 15))) (.path 5 0 1 2 15 14)) (.path 0 1 2 9 14 15))))))))) (.path 2 9 14 7 0 10)) (.path 8 1 0 7 14 9)) (.path 9 2 1 0 7 14)) (.path 7 0 1 2 13 14)))) (.path 2 13 12 7 0 10)) (.path 0 1 12 13 6 9))) (.path 2 13 6 7 0 11))) (.path 5 0 1 2 13 6)) (.path 2 1 0 7 6 13)) (.branch 13 9 (.path 1 0 7 6 9 13) (.branch 13 2 (.path 6 7 0 1 2 13) (.path 6 9 2 1 12 13)))))) (.path 8 6 10 0 5 12)) (.path 2 3 10 0 5 12))) (.path 2 1 10 6 7 12))) (.path 5 12 11 10 6 7)) (.branch 12 9 (.branch 12 7 (.branch 12 4 (.branch 12 1 (.branch 12 3 (.branch 12 8 (.path 5 0 10 3 12 8) (.branch 12 2 (.path 2 12 11 10 6 8) (.path 0 10 4 12 9 2))) (.path 3 10 0 5 9 12)) (.branch 12 2 (.branch 12 8 (.path 0 10 6 8 12 2) (.path 0 1 8 4 12 9)) (.path 2 1 0 5 4 12))) (.path 4 10 0 7 12 9)) (.branch 12 8 (.path 5 0 7 6 8 12) (.path 8 6 7 0 11 12))) (.branch 12 2 (.path 10 0 5 9 2 12) (.branch 12 7 (.path 2 9 5 0 7 12) (.branch 12 8 (.path 5 0 7 6 8 12) (.path 8 6 7 0 11 12))))))))) (.path 1 11 4 3 7 6)) (.branch 11 3 (.path 6 8 1 0 11 3) (.branch 11 2 (.path 8 6 7 0 11 2) (.branch 11 5 (.next ⟨0,6,10⟩ (.branch 12 7 (.branch 12 2 (.branch 12 5 (.path 2 12 5 0 10 6) (.branch 12 8 (.path 0 10 6 8 12 2) (.path 2 12 11 10 6 8))) (.branch 12 1 (.branch 12 9 (.path 2 9 12 7 0 10) (.branch 12 5 (.branch 12 3 (.branch 12 8 (.branch 12 4 (.path 6 9 2 1 12 4) (.next ⟨0,7,1⟩ (.branch 13 2 (.branch 13 6 (.branch 13 5 (.branch 13 11 (.branch 13 8 (.branch 13 3 (.branch 13 9 (.path 1 0 7 3 13 9) (.path 0 1 12 13 6 9)) (.path 3 7 0 1 8 13)) (.branch 13 4 (.path 7 0 1 2 13 4) (.branch 13 9 (.branch 13 3 (.path 0 1 8 4 3 13) (.branch 13 10 (.next ⟨1,0,2⟩ (.branch 14 8 (.branch 14 9 (.branch 14 7 (.branch 14 10 (.branch 14 3 (.branch 14 5 (.branch 14 11 (.branch 14 6 (.path 0 1 2 3 14 6) (.branch 14 4 (.path 2 1 0 7 14 4) (.branch 14 12 (.path 0 1 12 14 9 6) (.path 0 1 12 3 14 9)))) (.path 11 0 1 2 3 14)) (.path 5 0 1 2 3 14)) (.branch 14 4 (.path 0 1 2 3 4 14) (.branch 14 5 (.path 3 2 1 0 5 14) (.branch 14 11 (.path 3 2 1 0 11 14) (.branch 14 6 (.type 14) (.branch 14 12 (.path 0 1 12 14 9 6) (.next ⟨0,1,9⟩ (.branch 15 2 (.branch 15 5 (.branch 15 8 (.branch 15 7 (.branch 15 11 (.branch 15 10 (.branch 15 12 (.path 0 1 12 15 14 9) (.branch 15 3 (.path 0 1 12 3 15 14) (.branch 15 4 (.path 0 1 12 3 4 15) (.branch 15 13 (.path 1 0 7 15 13 9) (.path 0 1 12 13 14 15))))) (.path 9 2 15 7 0 10)) (.path 11 0 1 2 15 14)) (.branch 15 11 (.branch 15 6 (.branch 15 12 (.path 0 1 12 15 6 9) (.path 0 7 12 8 15 2)) (.path 6 7 0 1 2 15)) (.path 11 0 1 2 15 14))) (.branch 15 6 (.branch 15 11 (.branch 15 4 (.branch 15 7 (.branch 15 12 (.path 0 1 12 15 6 9) (.path 9 2 15 4 8 12)) (.path 7 0 1 2 15 4)) (.branch 15 7 (.path 4 8 1 0 7 15) (.branch 15 12 (.path 0 1 12 15 6 9) (.branch 15 3 (.path 0 1 8 4 3 15) (.branch 15 10 (.path 9 2 15 10 0 7) (.branch 15 13 (.next ⟨0,2,9⟩ (.branch 16 1 (.branch 16 3 (.branch 16 7 (.path 0 7 16 15 2 9) (.branch 16 6 (.branch 16 14 (.branch 16 4 (.branch 16 5 (.branch 16 13 (.path 7 0 1 16 13 9) (.path 7 0 1 16 15 13)) (.path 9 5 0 1 16 3)) (.branch 16 5 (.branch 16 11 (.branch 16 13 (.path 7 0 1 16 13 9) (.path 7 0 1 16 15 13)) (.path 9 11 0 1 16 3)) (.path 9 5 0 1 16 3))) (.path 0 1 16 6 9 14)) (.path 9 6 7 0 1 16))) (.branch 16 7 (.path 0 7 16 15 2 9) (.path 3 7 0 1 16 15))) (.branch 16 7 (.path 9 2 1 0 7 16) (.path 7 0 1 2 15 16)))) (.path 0 1 12 13 6 15))))))) (.path 11 0 1 2 15 6)) (.path 6 8 1 0 5 15))) (.path 5 0 1 2 15 14)) (.path 0 1 2 9 14 15))))))))) (.path 2 9 14 7 0 10)) (.path 7 0 1 2 9 14)) (.path 0 1 8 14 13 9)) (.branch 14 7 (.path 8 1 0 7 14 13) (.path 7 0 1 2 13 14)))) (.path 2 13 12 7 0 10))) (.path 0 1 12 13 6 9)))) (.path 11 0 1 2 13 6)) (.path 5 0 1 2 13 6)) (.path 6 7 0 1 2 13)) (.branch 13 9 (.path 7 0 1 2 9 13) (.branch 13 6 (.path 2 1 0 7 6 13) (.path 6 9 2 1 12 13)))))) (.path 8 6 10 0 5 12)) (.path 2 3 10 0 5 12)) (.path 6 9 5 0 1 12))) (.path 2 1 10 6 7 12))) (.branch 12 8 (.branch 12 3 (.branch 12 5 (.branch 12 2 (.path 2 12 5 0 7 6) (.branch 12 9 (.branch 12 4 (.path 0 10 4 12 9 2) (.path 7 0 10 4 8 12)) (.branch 12 1 (.path 9 6 7 0 1 12) (.path 10 1 2 9 5 12)))) (.path 5 0 7 3 12 8)) (.path 3 7 0 11 12 8)) (.path 8 6 7 0 11 12)))) (.path 5 9 11 10 1 8))))) (.path 4 8 6 7 0 11)) (.branch 11 1 (.branch 11 3 (.branch 11 4 (.path 6 7 0 1 11 4) (.branch 11 5 (.path 8 6 7 0 5 11) (.branch 11 2 (.next ⟨3,6,10⟩ (.branch 12 7 (.branch 12 5 (.branch 12 2 (.path 6 10 3 2 12 5) (.branch 12 8 (.path 2 3 10 6 8 12) (.path 2 11 12 7 6 8))) (.branch 12 4 (.branch 12 9 (.path 5 9 12 7 3 10) (.branch 12 2 (.branch 12 0 (.branch 12 8 (.branch 12 1 (.path 1 12 4 5 9 6) (.next ⟨3,7,4⟩ (.branch 13 5 (.branch 13 6 (.branch 13 2 (.branch 13 11 (.branch 13 8 (.branch 13 0 (.branch 13 9 (.path 4 3 7 0 13 9) (.path 3 4 12 13 6 9)) (.path 0 7 3 2 13 8)) (.branch 13 1 (.path 1 13 5 4 3 7) (.branch 13 9 (.branch 13 0 (.path 3 4 8 1 0 13) (.branch 13 10 (.next ⟨2,3,4⟩ (.branch 14 8 (.branch 14 7 (.branch 14 9 (.branch 14 10 (.branch 14 5 (.branch 14 1 (.branch 14 12 (.branch 14 0 (.path 0 14 8 4 3 2) (.branch 14 6 (.path 4 3 2 1 14 6) (.path 3 4 12 14 9 6))) (.path 1 14 13 12 4 3)) (.path 1 2 3 4 5 14)) (.branch 14 0 (.path 2 3 4 5 0 14) (.branch 14 1 (.path 3 4 5 0 1 14) (.branch 14 11 (.path 4 5 0 1 11 14) (.branch 14 6 (.type 14) (.branch 14 12 (.path 1 0 12 14 9 6) (.next ⟨9,3,4⟩ (.branch 15 5 (.branch 15 2 (.branch 15 8 (.branch 15 7 (.branch 15 11 (.branch 15 10 (.branch 15 12 (.path 3 4 12 15 14 9) (.branch 15 0 (.path 3 4 12 0 15 14) (.branch 15 1 (.path 3 4 12 0 1 15) (.branch 15 13 (.path 1 0 7 15 13 9) (.path 1 0 12 13 14 15))))) (.path 9 2 15 8 4 10)) (.path 11 3 4 5 15 14)) (.branch 15 11 (.branch 15 6 (.branch 15 12 (.path 3 4 12 15 6 9) (.path 3 7 12 8 15 5)) (.path 6 7 3 2 15 5)) (.path 11 3 4 5 15 14))) (.branch 15 6 (.branch 15 11 (.branch 15 1 (.branch 15 7 (.branch 15 12 (.path 3 4 12 15 6 9) (.path 12 8 1 15 5 9)) (.path 1 15 5 4 3 7)) (.branch 15 7 (.path 4 8 1 2 15 7) (.branch 15 12 (.path 1 8 12 15 5 9) (.branch 15 0 (.path 3 4 8 1 0 15) (.branch 15 10 (.path 9 2 15 10 0 7) (.branch 15 13 (.next ⟨9,2,3⟩ (.branch 16 4 (.branch 16 7 (.branch 16 1 (.branch 16 5 (.branch 16 10 (.branch 16 12 (.branch 16 6 (.branch 16 14 (.branch 16 0 (.path 0 16 4 3 2 9) (.path 0 7 16 15 2 9)) (.path 14 9 2 1 16 4)) (.path 6 9 2 1 16 4)) (.path 5 16 10 3 2 12)) (.path 3 10 1 16 5 9)) (.path 5 9 2 1 16 7)) (.branch 16 0 (.path 9 2 1 0 16 4) (.path 0 1 2 3 4 16))) (.branch 16 0 (.path 0 16 4 3 2 9) (.path 0 7 3 2 15 16))) (.branch 16 5 (.branch 16 7 (.branch 16 8 (.path 9 2 3 4 8 16) (.path 8 4 3 2 15 16)) (.path 7 3 2 9 5 16)) (.branch 16 8 (.path 9 2 3 4 8 16) (.path 8 4 3 2 15 16))))) (.path 1 0 12 13 6 15))))))) (.path 11 2 15 5 4 8)) (.path 6 8 4 3 2 15))) (.path 2 3 4 5 15 14)) (.path 3 4 5 9 14 15))))))))) (.path 8 14 9 2 3 10)) (.path 9 2 3 4 8 14)) (.path 7 3 2 13 14 8)) (.path 8 4 3 2 13 14))) (.path 3 10 0 12 13 9))) (.path 1 8 12 13 5 9)))) (.path 11 3 4 5 13 6)) (.path 2 3 4 5 13 6)) (.path 6 7 3 4 5 13)) (.branch 13 9 (.path 7 3 4 5 9 13) (.branch 13 6 (.path 5 4 3 7 6 13) (.path 6 9 5 4 12 13)))))) (.path 0 12 2 9 6 8)) (.path 5 0 10 3 2 12)) (.path 6 9 2 3 4 12))) (.path 5 4 10 6 7 12))) (.branch 12 8 (.branch 12 0 (.branch 12 2 (.branch 12 5 (.path 6 7 3 2 12 5) (.branch 12 9 (.branch 12 1 (.path 3 10 1 12 9 5) (.path 7 6 10 1 2 12)) (.branch 12 4 (.path 9 6 7 0 12 4) (.path 4 10 0 12 2 9)))) (.path 2 3 7 0 12 8)) (.path 0 7 3 11 12 8)) (.path 8 6 7 3 11 12)))) (.path 2 9 11 10 0 7)))) (.path 3 7 0 1 11 9)) (.path 1 0 7 6 9 11))) (.branch 11 2 (.branch 11 0 (.path 8 6 7 0 11 2) (.path 0 7 6 9 2 11)) (.branch 11 1 (.path 7 6 9 2 1 11) (.branch 11 5 (.path 8 1 2 9 5 11) (.path 5 9 2 1 10 11))))))
end IN1357Chase


namespace IN1357Chase
set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem certified {V : Type*} {G : SimpleGraph V} {x : Nat → V}
    (hp : IsPkFree G 6) (single : Singleton G x) (real : Real G x 11 initial) :
    CopsCanWinFrom G 3 (fun i => x ((⟨7,8,9⟩ : Three).atSite i)) (x 10) := by
  by_contra lose
  exact sound tree (by decide) hp single real lose (by decide +kernel)
end IN1357Chase


namespace IN1357Chase

open Op606Tableau

def marks {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p0 p1 p2 y : V) (i : Nat) : V :=
  if h : i<6 then f ⟨i,h⟩ else if i=6 then r else if i=7 then p0 else
    if i=8 then p1 else if i=9 then p2 else y

theorem represent {V : Type*} (G : SimpleGraph V) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p0 p1 p2 y : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (rp0 : G.Adj r p0) (rp1 : G.Adj r p1) (rp2 : G.Adj r p2) (ry : G.Adj r y)
    (s0 : Op606Force.sign f p0 9) (s1 : Op606Force.sign f p1 18)
    (s2 : Op606Force.sign f p2 36) (sy : Op606Force.sign f y 27)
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
  have sy' (i : Fin 6) : G.Adj (f i) y ↔ (27:Nat).testBit i.val=true := (G.adj_comm _ _).trans (sy i)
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

end IN1357Chase

theorem pk_free_six_hole_mask27_independent_gate_chase {V : Type*}
    (G : SimpleGraph V) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p0 p1 p2 y : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (rp0 : G.Adj r p0) (rp1 : G.Adj r p1) (rp2 : G.Adj r p2) (ry : G.Adj r y)
    (s0 : Op606Force.sign f p0 9) (s1 : Op606Force.sign f p1 18)
    (s2 : Op606Force.sign f p2 36) (sy : Op606Force.sign f y 27)
    (n01 : ¬G.Adj p0 p1) (n02 : ¬G.Adj p0 p2) (n12 : ¬G.Adj p1 p2)
    (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2) :
    CopsCanWinFrom G 3 ![p0,p1,p2] y := by
  let x := IN1357Chase.marks f r p0 p1 p2 y
  have hsingle : IN1357Chase.Singleton G x := by
    intro z e
    have e' : G.Adj r z := by simpa [x,IN1357Chase.marks] using e
    obtain ⟨i,hi⟩ := single z e'
    exact ⟨i,by simpa [x,IN1357Chase.marks,i.isLt] using hi⟩
  have real := IN1357Chase.represent G f r p0 p1 p2 y far rp0 rp1 rp2 ry s0 s1 s2 sy
    n01 n02 n12 ny0 ny1 ny2
  have pos : (fun i : Fin 3 => x ((⟨7,8,9⟩ : Op606Tableau.Three).atSite i)) = ![p0,p1,p2] := by
    funext i
    fin_cases i <;> rfl
  have result := IN1357Chase.certified hp hsingle real
  rw [pos] at result
  simpa [x,IN1357Chase.marks] using result
