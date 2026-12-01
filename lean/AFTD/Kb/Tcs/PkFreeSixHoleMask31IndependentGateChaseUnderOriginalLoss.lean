import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfFourConsecutiveContacts
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfThreeContactsWithAntipodes
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonLossRequiresEveryAntipodalExit
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# pk_free_six_hole_mask31_independent_gate_chase_under_original_loss

Topic: graphs   Node: 88e84a749f22

Provenance: helper lemma. Conditional pursuit lemma for OP-606, arXiv:2610.36290, Conjecture 1.1; experiments 46417, 46419 and independent replay 46420.

In a connected graph without an induced six-vertex path, fix an induced six-cycle and a singleton far robber such that three consecutive cycle cops lose. If three pairwise nonadjacent pure exits of distinct antipodal types all avoid a mask-31 exit, then three cops placed on those pure exits can capture a robber at that exit.
-/

namespace IN1357Profile31

def allowed (m : Nat) : Prop := m ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 20, 21, 23, 24, 27, 28, 29, 31, 32, 33, 34, 35, 36, 40, 42, 43, 45, 46, 47, 48, 49, 53, 54, 55, 56, 58, 59, 61, 62, 63]

instance (m : Nat) : Decidable (allowed m) := by
  unfold allowed
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem classify : ∀ (m : Fin 64), m.val=0 ∨ allowed m.val ∨
    (∃ s : Fin 6, ∀ i : Fin 6, m.val.testBit (i+s).val=true ↔ (15:Nat).testBit i.val=true) ∨
    (∃ a b : Fin 6, b≠a ∧ b≠3+a ∧ ∀ i : Fin 6,
      m.val.testBit i.val=true ↔ i=a ∨ i=3+a ∨ i=b) := by
  unfold allowed
  decide +kernel

theorem from_loss {V : Type*} (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) (z : V) (rz : G.Adj r z) :
    ∃ m : Fin 64, allowed m.val ∧ ∀ i : Fin 6, G.Adj z (f i) ↔ m.val.testBit i.val=true := by
  let m := Op606Force.number f z
  have sign : Op606Force.sign f z m.val := Op606Force.numbered f z
  rcases classify m with empty|good|four|three
  · obtain ⟨i,hi⟩ := single z rz
    have := (sign i).mp hi
    simp [empty] at this
  · exact ⟨m,good,sign⟩
  · obtain ⟨s,hs⟩ := four
    have rot : Op606Force.sign (Op606Rotation.turn f s) z 15 := by
      intro i
      change G.Adj z (f (i+s)) ↔ _
      exact (sign (i+s)).trans (hs i)
    exact (lose (pk_free_six_hole_singleton_deep_robber_of_four_consecutive_contacts
      G hc hp f r far single z rz s rot)).elim
  · obtain ⟨a,b,ba,b3,hs⟩ := three
    have sig : ∀ i : Fin 6, G.Adj z (f i) ↔ i=a ∨ i=3+a ∨ i=b := by
      intro i; exact (sign i).trans (hs i)
    exact (lose (pk_free_six_hole_singleton_deep_robber_of_three_contacts_with_antipodes
      G hc hp f r far single z rz a b ba b3 sig)).elim

end IN1357Profile31



open Op606Tableau

namespace IN1357Mask31Kernel

def Profile {V : Type*} (G : SimpleGraph V) (x : Nat → V) : Prop :=
  ∀ z, G.Adj (x 6) z → ∃ m : Fin 64, IN1357Profile31.allowed m.val ∧
    ∀ j : Fin 6, G.Adj z (x j.val) ↔ m.val.testBit j.val=true

theorem profile_extend {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n : Nat}
    (h : Profile G x) (hn : 6<n) (y : V) : Profile G (Function.update x n y) := by
  have small (i : Nat) (le : i≤6) : Function.update x n y i=x i :=
    Function.update_of_ne (by omega) ..
  intro z e
  rw [small 6 (by omega)] at e
  obtain ⟨m,hm,hj⟩ := h z e
  refine ⟨m,hm,?_⟩
  intro j
  rw [small j.val (by have:=j.isLt; omega)]
  exact hj j

def bad (m : Mem) (u : Nat) : Bool :=
  see m 6 u true && decide (∀ t : Fin 64, IN1357Profile31.allowed t.val →
    ∃ j : Fin 6, m u j.val=some (!(t.val.testBit j.val)))

theorem bad_false {V : Type*} {G : SimpleGraph V} {x : Nat → V} {n m u}
    (s : Profile G x) (h : Real G x n m) (hit : bad m u=true) : False := by
  simp only [bad, Bool.and_eq_true, decide_eq_true_eq] at hit
  obtain ⟨t,allowed,sgn⟩ := s _ (h.edge hit.1)
  obtain ⟨j,hj⟩ := hit.2 t allowed
  by_cases b : t.val.testBit j.val=true
  · have n : m u j.val=some false := by simpa [b] using hj
    exact h.nonedge (by simpa [see] using n) ((sgn j).mpr b)
  · have bf : t.val.testBit j.val=false := Bool.eq_false_iff.mpr b
    have p : m u j.val=some true := by simpa [bf] using hj
    have e := (sgn j).mp (h.edge (by simpa [see] using p))
    simp [bf] at e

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
    (hn : 6<n) (hp : IsPkFree G 6) (s : Profile G x) (h : Real G x n m) (l : Lost G x c r)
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
    exact ih (by omega) (profile_extend s hn y) h' l' ok.2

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

end IN1357Mask31Kernel

open Op606Tableau
open IN1357Mask31Kernel
namespace IN1357Mask31

def mask31 (i : Nat) : Nat := if i=7 then 9 else if i=8 then 18 else if i=9 then 36 else 31

def baseEdge31 (i j : Nat) : Bool :=
  let a:=min i j
  let b:=max i j
  if a=b then false
  else if b<6 then decide (b=a+1 ∨ (a=0 ∧ b=5))
  else if a<6 then if b=6 then false else (mask31 b).testBit a
  else if a=6 then true else false

def initial31 : Mem := fun i j =>
  if i<11 ∧ j<11 then some (baseEdge31 i j) else none

set_option maxRecDepth 10000 in
def tree : IN1357Mask31Kernel.Cert := (.next ⟨3,1,2⟩ (.branch 11 9 (.branch 11 7 (.branch 11 8 (.branch 11 0 (.branch 11 4 (.branch 11 5 (.path 1 2 3 7 11 5) (.branch 11 6 (.path 3 2 1 0 11 6) (.next ⟨2,1,10⟩ (.branch 12 3 (.branch 12 8 (.branch 12 9 (.branch 12 0 (.branch 12 5 (.branch 12 6 (.type 12) (.path 2 10 6 8 12 5)) (.path 1 10 3 12 9 5)) (.path 0 10 2 9 12 8)) (.branch 12 5 (.path 1 10 3 12 5 9) (.path 5 9 2 1 8 12))) (.branch 12 9 (.path 8 1 10 3 12 9) (.branch 12 6 (.branch 12 5 (.path 8 1 2 3 12 5) (.branch 12 0 (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 7 (.next ⟨1,0,10⟩ (.branch 13 2 (.branch 13 5 (.branch 13 8 (.branch 13 7 (.branch 13 3 (.branch 13 4 (.branch 13 6 (.type 13) (.path 1 10 6 7 13 5)) (.path 1 10 4 5 13 7)) (.path 3 10 0 5 13 8)) (.path 7 0 10 2 13 8)) (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 12 13))) (.branch 13 4 (.branch 13 7 (.branch 13 8 (.path 5 0 10 2 13 8) (.branch 13 9 (.path 0 1 8 4 13 9) (.branch 13 6 (.path 5 0 1 2 13 6) (.branch 13 3 (.path 9 5 0 10 3 13) (.path 8 1 10 3 7 13))))) (.path 7 0 1 2 13 4)) (.path 4 5 0 1 2 13))) (.branch 13 9 (.branch 13 8 (.path 0 10 2 9 13 8) (.path 8 1 0 12 13 9)) (.path 9 2 1 0 12 13)))) (.next ⟨1,0,10⟩ (.branch 13 2 (.branch 13 5 (.branch 13 8 (.branch 13 7 (.branch 13 3 (.branch 13 4 (.branch 13 6 (.type 13) (.path 1 10 6 7 13 5)) (.path 1 10 4 5 13 7)) (.path 3 10 0 5 13 8)) (.path 7 0 10 2 13 8)) (.branch 13 6 (.branch 13 11 (.branch 13 4 (.type 13) (.path 4 8 1 0 12 13)) (.path 11 0 1 2 13 6)) (.path 6 8 1 0 5 13))) (.branch 13 4 (.branch 13 7 (.branch 13 8 (.path 5 0 10 2 13 8) (.branch 13 9 (.path 0 1 8 4 13 9) (.branch 13 6 (.path 5 0 1 2 13 6) (.branch 13 3 (.path 9 5 0 10 3 13) (.path 8 1 10 3 7 13))))) (.path 7 0 1 2 13 4)) (.path 4 5 0 1 2 13))) (.branch 13 9 (.branch 13 8 (.path 0 10 2 9 13 8) (.path 8 1 0 12 13 9)) (.path 9 2 1 0 12 13)))))) (.path 5 0 1 2 3 12))) (.path 6 8 1 2 3 12)))) (.branch 12 7 (.branch 12 9 (.path 1 10 3 7 12 9) (.branch 12 5 (.path 1 2 3 7 12 5) (.path 5 9 2 3 7 12))) (.path 1 2 3 7 11 12)))))) (.path 4 3 2 1 0 11)) (.branch 11 4 (.path 0 1 2 3 4 11) (.branch 11 5 (.path 3 2 1 0 5 11) (.branch 11 6 (.type 11) (.next ⟨2,1,10⟩ (.branch 12 3 (.branch 12 0 (.branch 12 9 (.branch 12 8 (.branch 12 5 (.branch 12 6 (.type 12) (.path 2 10 6 8 12 5)) (.path 1 10 3 12 9 5)) (.path 8 1 10 3 12 9)) (.branch 12 6 (.branch 12 5 (.path 1 10 3 12 5 9) (.branch 12 4 (.path 9 2 1 0 12 4) (.branch 12 8 (.path 2 9 5 0 12 8) (.branch 12 7 (.next ⟨1,0,10⟩ (.branch 13 5 (.branch 13 8 (.branch 13 2 (.branch 13 7 (.branch 13 3 (.branch 13 9 (.branch 13 4 (.branch 13 6 (.type 13) (.path 1 10 6 7 13 5)) (.path 4 10 0 7 13 9)) (.path 1 10 3 13 5 9)) (.path 3 10 0 5 13 8)) (.path 7 0 10 2 13 8)) (.path 2 10 0 5 13 8)) (.branch 13 2 (.branch 13 7 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.path 8 1 2 13 12 7)) (.branch 13 9 (.path 8 1 0 12 13 9) (.path 9 2 1 0 12 13)))) (.branch 13 9 (.branch 13 8 (.path 8 13 9 5 0 10) (.path 8 1 0 5 9 13)) (.branch 13 2 (.branch 13 4 (.branch 13 7 (.branch 13 8 (.path 9 5 0 1 8 13) (.branch 13 3 (.path 9 5 0 10 3 13) (.path 8 1 10 3 7 13))) (.path 7 0 1 2 13 4)) (.path 4 5 0 1 2 13)) (.path 9 2 1 0 12 13))))) (.next ⟨1,0,10⟩ (.branch 13 5 (.branch 13 8 (.branch 13 2 (.branch 13 7 (.branch 13 3 (.branch 13 9 (.branch 13 4 (.branch 13 6 (.type 13) (.path 1 10 6 7 13 5)) (.path 4 10 0 7 13 9)) (.path 1 10 3 13 5 9)) (.path 3 10 0 5 13 8)) (.path 7 0 10 2 13 8)) (.path 2 10 0 5 13 8)) (.branch 13 2 (.branch 13 7 (.branch 13 4 (.branch 13 6 (.type 13) (.path 6 8 1 0 5 13)) (.path 4 8 1 0 7 13)) (.branch 13 6 (.branch 13 11 (.branch 13 4 (.path 7 0 1 2 13 4) (.path 4 8 1 0 12 13)) (.path 11 7 0 1 2 13)) (.path 6 7 0 1 2 13))) (.branch 13 9 (.path 8 1 0 12 13 9) (.path 9 2 1 0 12 13)))) (.branch 13 9 (.branch 13 8 (.path 8 13 9 5 0 10) (.path 8 1 0 5 9 13)) (.branch 13 2 (.branch 13 4 (.branch 13 7 (.branch 13 8 (.path 9 5 0 1 8 13) (.branch 13 3 (.path 9 5 0 10 3 13) (.path 8 1 10 3 7 13))) (.path 7 0 1 2 13 4)) (.path 4 5 0 1 2 13)) (.path 9 2 1 0 12 13))))))))) (.path 6 9 2 1 0 12))) (.path 0 1 2 3 12 11)) (.branch 12 9 (.branch 12 7 (.path 1 10 3 7 12 9) (.path 1 2 3 7 11 12)) (.branch 12 5 (.branch 12 7 (.path 1 2 3 7 12 5) (.path 1 2 3 7 11 12)) (.branch 12 0 (.path 3 2 1 0 12 11) (.path 0 1 2 9 11 12)))))))))) (.path 8 1 2 3 7 11)) (.branch 11 0 (.branch 11 4 (.branch 11 8 (.path 2 3 7 0 11 8) (.branch 11 6 (.path 3 2 1 0 11 6) (.branch 11 5 (.next ⟨2,1,9⟩ (.branch 12 8 (.branch 12 3 (.branch 12 5 (.branch 12 10 (.branch 12 0 (.branch 12 6 (.type 12) (.path 6 9 2 1 0 12)) (.branch 12 6 (.path 0 1 2 3 12 6) (.branch 12 7 (.path 9 2 1 0 7 12) (.branch 12 4 (.next ⟨1,10,2⟩ (.branch 13 9 (.branch 13 0 (.branch 13 8 (.branch 13 3 (.branch 13 5 (.branch 13 7 (.branch 13 11 (.branch 13 4 (.branch 13 6 (.type 13) (.path 1 10 6 7 13 5)) (.path 2 1 0 13 12 4)) (.path 1 2 3 13 5 11)) (.branch 13 6 (.type 13) (.path 2 10 6 8 13 5))) (.path 1 10 3 13 9 5)) (.path 3 10 1 8 13 9)) (.branch 13 4 (.branch 13 3 (.path 8 1 10 3 13 9) (.branch 13 7 (.path 8 1 2 3 7 13) (.branch 13 6 (.path 3 2 1 0 13 6) (.branch 13 11 (.branch 13 5 (.next ⟨0,11,9⟩ (.branch 14 7 (.branch 14 2 (.branch 14 8 (.path 0 11 9 2 14 8) (.branch 14 1 (.branch 14 6 (.branch 14 4 (.branch 14 12 (.branch 14 3 (.path 9 11 0 1 14 3) (.branch 14 10 (.branch 14 5 (.next ⟨0,5,9⟩ (.branch 15 7 (.branch 15 2 (.branch 15 8 (.path 0 5 9 2 15 8) (.branch 15 1 (.branch 15 6 (.branch 15 4 (.type 15) (.path 4 5 0 1 15 6)) (.path 6 9 5 0 1 15)) (.branch 15 6 (.path 5 0 1 2 15 6) (.branch 15 4 (.branch 15 12 (.branch 15 13 (.path 6 8 1 0 13 15) (.branch 15 11 (.path 6 8 1 0 11 15) (.path 9 11 0 1 14 15))) (.path 0 1 2 15 4 12)) (.path 4 5 0 1 2 15))))) (.path 2 9 5 0 7 15)) (.branch 15 6 (.branch 15 1 (.branch 15 3 (.path 9 5 0 1 15 3) (.branch 15 2 (.path 5 0 7 3 2 15) (.branch 15 4 (.branch 15 12 (.branch 15 11 (.path 2 3 7 0 11 15) (.path 0 11 9 2 14 15)) (.path 3 12 5 0 1 15)) (.path 3 4 5 0 1 15)))) (.path 1 0 5 9 6 15)) (.branch 15 8 (.path 5 0 7 6 8 15) (.branch 15 1 (.path 6 9 5 0 1 15) (.branch 15 2 (.path 6 7 0 1 2 15) (.branch 15 3 (.path 5 0 1 2 3 15) (.branch 15 11 (.path 3 2 1 0 11 15) (.path 9 11 0 1 14 15))))))))) (.type 14)) (.path 3 10 1 14 13 9))) (.path 12 11 0 1 14 6)) (.path 4 11 0 1 14 6)) (.path 6 9 11 0 1 14)) (.path 8 1 2 14 13 11))) (.path 2 9 11 0 7 14)) (.branch 14 6 (.branch 14 3 (.path 0 11 9 6 14 3) (.path 3 7 6 14 13 11)) (.branch 14 8 (.path 11 0 7 6 8 14) (.path 8 6 7 0 13 14))))) (.next ⟨0,11,1⟩ (.branch 14 8 (.branch 14 7 (.branch 14 2 (.branch 14 5 (.branch 14 10 (.branch 14 4 (.branch 14 12 (.branch 14 6 (.path 11 0 1 2 14 6) (.branch 14 9 (.branch 14 3 (.path 3 14 8 1 0 11) (.next ⟨0,5,10⟩ (.branch 15 7 (.branch 15 1 (.branch 15 9 (.branch 15 8 (.path 8 15 9 5 0 10) (.branch 15 4 (.branch 15 12 (.branch 15 11 (.branch 15 3 (.branch 15 6 (.type 15) (.path 0 11 15 14 8 6)) (.path 3 10 0 5 9 15)) (.path 5 11 10 1 15 7)) (.path 8 12 5 0 7 15)) (.path 8 4 5 0 7 15))) (.branch 15 2 (.branch 15 6 (.branch 15 4 (.type 15) (.path 4 5 0 1 15 6)) (.path 6 9 5 0 1 15)) (.path 2 9 5 0 7 15))) (.branch 15 8 (.branch 15 9 (.path 8 15 9 5 0 10) (.path 9 5 0 1 8 15)) (.branch 15 2 (.branch 15 4 (.branch 15 12 (.branch 15 6 (.path 5 0 1 2 15 6) (.branch 15 11 (.path 6 8 1 0 11 15) (.path 11 0 1 8 14 15))) (.path 0 1 2 15 4 12)) (.path 4 5 0 1 2 15)) (.branch 15 9 (.path 8 1 0 5 9 15) (.path 9 2 1 0 7 15))))) (.branch 15 1 (.branch 15 6 (.branch 15 3 (.branch 15 9 (.branch 15 8 (.path 5 0 7 3 15 8) (.branch 15 4 (.path 7 0 10 4 15 9) (.path 4 5 0 1 15 6))) (.path 9 5 0 1 15 3)) (.branch 15 4 (.branch 15 12 (.branch 15 2 (.path 5 0 7 3 2 15) (.branch 15 9 (.path 3 7 0 1 15 9) (.branch 15 13 (.path 2 3 7 0 13 15) (.branch 15 11 (.path 2 3 7 0 11 15) (.branch 15 8 (.next ⟨1,0,10⟩ (.branch 16 2 (.branch 16 7 (.branch 16 8 (.branch 16 5 (.branch 16 13 (.branch 16 11 (.branch 16 3 (.branch 16 9 (.branch 16 4 (.branch 16 12 (.branch 16 6 (.type 16) (.path 1 10 6 7 16 5)) (.path 0 1 2 16 4 12)) (.path 4 10 0 7 16 9)) (.path 1 10 3 16 5 9)) (.path 3 10 0 5 16 8)) (.path 1 10 11 5 16 7)) (.path 13 0 10 2 16 8)) (.path 5 0 10 2 16 8)) (.path 0 10 2 16 15 8)) (.path 7 0 10 2 16 15)) (.branch 16 9 (.path 0 10 2 9 16 15) (.branch 16 3 (.branch 16 8 (.branch 16 5 (.path 2 10 0 5 16 8) (.path 5 0 1 2 3 16)) (.path 0 10 3 16 15 8)) (.branch 16 7 (.path 9 2 1 0 7 16) (.path 3 7 0 1 15 16)))))) (.next ⟨1,0,10⟩ (.branch 16 2 (.branch 16 7 (.branch 16 8 (.branch 16 5 (.branch 16 13 (.branch 16 11 (.branch 16 3 (.branch 16 9 (.branch 16 4 (.branch 16 12 (.branch 16 6 (.type 16) (.path 1 10 6 7 16 5)) (.path 0 1 2 16 4 12)) (.path 4 10 0 7 16 9)) (.path 1 10 3 16 5 9)) (.path 3 10 0 5 16 8)) (.path 1 10 11 5 16 7)) (.path 13 0 10 2 16 8)) (.path 5 0 10 2 16 8)) (.branch 16 5 (.branch 16 13 (.branch 16 11 (.path 7 16 11 10 1 8) (.path 8 1 2 16 5 11)) (.path 13 0 10 2 16 15)) (.path 5 0 10 2 16 15))) (.path 7 0 10 2 16 15)) (.branch 16 9 (.path 0 10 2 9 16 15) (.branch 16 3 (.branch 16 11 (.branch 16 8 (.branch 16 5 (.path 2 10 0 5 16 8) (.path 5 0 1 2 3 16)) (.path 3 16 11 0 1 8)) (.path 11 0 1 2 3 16)) (.branch 16 7 (.path 9 2 1 0 7 16) (.path 3 7 0 1 15 16))))))))))) (.path 3 12 5 0 1 15)) (.path 3 4 5 0 1 15))) (.branch 15 9 (.branch 15 3 (.branch 15 8 (.path 5 0 7 3 15 8) (.branch 15 13 (.path 8 6 7 0 13 15) (.branch 15 4 (.path 6 7 0 1 15 4) (.branch 15 11 (.path 8 6 7 0 11 15) (.branch 15 12 (.path 7 0 1 15 12 4) (.branch 15 2 (.next ⟨0,14,2⟩ (.branch 16 1 (.branch 16 7 (.branch 16 9 (.branch 16 5 (.branch 16 13 (.branch 16 8 (.branch 16 10 (.branch 16 11 (.path 0 11 16 8 14 2) (.path 2 15 16 7 0 11)) (.path 2 10 0 5 16 8)) (.branch 16 6 (.branch 16 11 (.path 0 11 16 6 8 14) (.path 2 15 16 7 0 11)) (.path 2 15 16 7 6 8))) (.path 2 15 16 5 0 13)) (.path 2 15 16 7 0 5)) (.branch 16 5 (.branch 16 13 (.branch 16 11 (.branch 16 6 (.path 0 1 16 6 9 14) (.branch 16 10 (.branch 16 8 (.path 0 11 16 8 14 2) (.path 0 11 16 15 14 8)) (.path 9 2 10 0 7 16))) (.path 14 9 11 0 1 16)) (.path 2 15 16 5 0 13)) (.path 2 9 5 0 7 16))) (.branch 16 6 (.path 0 7 6 16 15 2) (.path 6 7 14 2 1 16))) (.branch 16 8 (.branch 16 7 (.branch 16 9 (.branch 16 10 (.branch 16 11 (.path 14 2 1 0 11 16) (.path 2 15 16 7 0 11)) (.path 2 10 0 7 16 8)) (.path 9 2 1 0 7 16)) (.branch 16 3 (.branch 16 11 (.path 14 2 1 0 11 16) (.path 11 0 1 2 3 16)) (.path 3 7 0 1 8 16))) (.branch 16 6 (.branch 16 11 (.path 2 1 0 11 16 6) (.path 11 0 1 8 6 16)) (.branch 16 7 (.path 2 1 8 6 7 16) (.path 6 7 0 1 15 16)))))) (.path 7 0 10 2 9 15))))))) (.path 3 7 0 1 15 9)) (.path 6 9 5 0 1 15))) (.branch 15 8 (.branch 15 3 (.path 3 15 8 1 0 5) (.path 3 7 0 1 8 15)) (.branch 15 6 (.path 5 0 1 8 6 15) (.branch 15 9 (.path 8 1 0 5 9 15) (.branch 15 2 (.path 6 7 0 1 2 15) (.branch 15 3 (.path 5 0 1 2 3 15) (.branch 15 11 (.path 3 2 1 0 11 15) (.path 11 0 1 2 14 15))))))))))) (.path 9 11 0 1 8 14))) (.path 0 1 2 14 4 12)) (.path 4 11 0 1 2 14)) (.path 1 10 11 5 14 7)) (.path 1 2 14 13 11 5)) (.path 2 1 8 14 13 11)) (.branch 14 3 (.path 3 14 8 1 0 11) (.path 3 7 0 1 8 14))) (.branch 14 7 (.branch 14 2 (.path 8 1 2 14 13 11) (.branch 14 9 (.path 8 1 0 7 14 9) (.path 9 2 1 0 7 14))) (.branch 14 6 (.path 11 0 1 8 6 14) (.path 6 8 1 0 13 14)))))) (.path 8 1 10 11 9 13))))) (.path 2 1 0 13 12 4))) (.path 0 1 2 9 13 12)) (.branch 13 8 (.branch 13 5 (.path 9 5 13 8 1 10) (.path 5 9 2 1 8 13)) (.path 9 2 1 8 12 13)))) (.next ⟨1,10,2⟩ (.branch 13 9 (.branch 13 8 (.branch 13 0 (.branch 13 3 (.branch 13 5 (.branch 13 7 (.branch 13 11 (.branch 13 4 (.branch 13 6 (.type 13) (.path 1 10 6 7 13 5)) (.path 1 10 4 5 13 7)) (.path 1 2 3 13 5 11)) (.branch 13 6 (.type 13) (.path 2 10 6 8 13 5))) (.path 1 10 3 13 9 5)) (.path 3 10 1 8 13 9)) (.path 0 1 2 9 13 12)) (.branch 13 0 (.branch 13 4 (.branch 13 3 (.path 8 1 10 3 13 9) (.branch 13 7 (.path 8 1 2 3 7 13) (.branch 13 6 (.path 3 2 1 0 13 6) (.branch 13 11 (.branch 13 5 (.next ⟨0,11,9⟩ (.branch 14 7 (.branch 14 2 (.branch 14 8 (.path 0 11 9 2 14 8) (.branch 14 1 (.branch 14 6 (.branch 14 4 (.branch 14 12 (.branch 14 3 (.path 9 11 0 1 14 3) (.branch 14 10 (.branch 14 5 (.next ⟨0,5,9⟩ (.branch 15 7 (.branch 15 2 (.branch 15 8 (.path 0 5 9 2 15 8) (.branch 15 1 (.branch 15 6 (.branch 15 4 (.type 15) (.path 4 5 0 1 15 6)) (.path 6 9 5 0 1 15)) (.branch 15 6 (.path 5 0 1 2 15 6) (.branch 15 4 (.branch 15 12 (.branch 15 13 (.path 6 8 1 0 13 15) (.branch 15 11 (.path 6 8 1 0 11 15) (.path 9 11 0 1 14 15))) (.path 12 5 0 1 2 15)) (.path 4 5 0 1 2 15))))) (.path 2 9 5 0 7 15)) (.branch 15 6 (.branch 15 1 (.branch 15 3 (.path 9 5 0 1 15 3) (.branch 15 2 (.path 5 0 7 3 2 15) (.branch 15 4 (.branch 15 12 (.branch 15 11 (.path 2 3 7 0 11 15) (.path 0 11 9 2 14 15)) (.path 0 1 15 4 3 12)) (.path 3 4 5 0 1 15)))) (.path 1 0 5 9 6 15)) (.branch 15 8 (.path 5 0 7 6 8 15) (.branch 15 1 (.path 6 9 5 0 1 15) (.branch 15 2 (.path 6 7 0 1 2 15) (.branch 15 3 (.path 5 0 1 2 3 15) (.branch 15 11 (.path 3 2 1 0 11 15) (.path 9 11 0 1 14 15))))))))) (.type 14)) (.path 3 10 1 14 13 9))) (.path 12 11 0 1 14 6)) (.path 4 11 0 1 14 6)) (.path 6 9 11 0 1 14)) (.path 8 1 2 14 13 11))) (.path 2 9 11 0 7 14)) (.branch 14 6 (.branch 14 3 (.path 0 11 9 6 14 3) (.path 3 7 6 14 13 11)) (.branch 14 8 (.path 11 0 7 6 8 14) (.path 8 6 7 0 13 14))))) (.next ⟨0,11,1⟩ (.branch 14 8 (.branch 14 7 (.branch 14 2 (.branch 14 5 (.branch 14 10 (.branch 14 4 (.branch 14 12 (.branch 14 6 (.path 11 0 1 2 14 6) (.branch 14 9 (.branch 14 3 (.path 3 14 8 1 0 11) (.next ⟨0,5,10⟩ (.branch 15 7 (.branch 15 1 (.branch 15 9 (.branch 15 8 (.path 8 15 9 5 0 10) (.branch 15 4 (.branch 15 12 (.branch 15 11 (.branch 15 3 (.branch 15 6 (.type 15) (.path 0 11 15 14 8 6)) (.path 3 10 0 5 9 15)) (.path 5 11 10 1 15 7)) (.path 0 7 15 4 8 12)) (.path 8 4 5 0 7 15))) (.branch 15 2 (.branch 15 6 (.branch 15 4 (.type 15) (.path 4 5 0 1 15 6)) (.path 6 9 5 0 1 15)) (.path 2 9 5 0 7 15))) (.branch 15 8 (.branch 15 2 (.path 5 0 10 2 15 8) (.path 2 10 0 7 15 8)) (.branch 15 2 (.branch 15 4 (.branch 15 12 (.branch 15 6 (.path 5 0 1 2 15 6) (.branch 15 11 (.path 6 8 1 0 11 15) (.path 11 0 1 8 14 15))) (.path 12 5 0 1 2 15)) (.path 4 5 0 1 2 15)) (.branch 15 9 (.path 8 1 0 5 9 15) (.path 9 2 1 0 7 15))))) (.branch 15 1 (.branch 15 3 (.branch 15 6 (.branch 15 9 (.branch 15 8 (.path 5 0 7 3 15 8) (.branch 15 4 (.path 7 0 10 4 15 9) (.path 4 5 0 1 15 6))) (.path 9 5 0 1 15 3)) (.branch 15 9 (.branch 15 8 (.path 5 0 7 3 15 8) (.branch 15 13 (.path 8 6 7 0 13 15) (.branch 15 11 (.path 8 6 7 0 11 15) (.branch 15 4 (.path 6 7 0 1 15 4) (.branch 15 12 (.path 6 7 0 1 15 12) (.branch 15 2 (.next ⟨0,14,2⟩ (.branch 16 1 (.branch 16 7 (.branch 16 9 (.branch 16 4 (.branch 16 12 (.branch 16 5 (.branch 16 13 (.branch 16 8 (.branch 16 10 (.branch 16 11 (.path 0 11 16 8 14 2) (.path 0 11 4 16 15 2)) (.path 2 10 0 5 16 8)) (.branch 16 6 (.branch 16 11 (.path 0 11 16 6 8 14) (.path 0 11 4 16 15 2)) (.path 2 15 16 4 8 6))) (.path 0 13 4 16 15 2)) (.path 0 5 4 16 15 2)) (.path 0 1 16 4 14 12)) (.path 0 1 16 9 14 4)) (.branch 16 5 (.branch 16 13 (.branch 16 11 (.branch 16 6 (.path 0 1 16 6 9 14) (.branch 16 8 (.path 0 11 16 8 14 2) (.path 0 11 16 15 14 8))) (.path 14 9 11 0 1 16)) (.path 2 15 16 5 0 13)) (.path 2 9 5 0 7 16))) (.branch 16 6 (.path 0 7 6 16 15 2) (.path 6 7 14 2 1 16))) (.branch 16 8 (.branch 16 7 (.branch 16 5 (.branch 16 13 (.branch 16 10 (.branch 16 11 (.path 14 2 1 0 11 16) (.path 2 15 16 7 0 11)) (.path 2 10 0 5 16 8)) (.path 2 15 16 5 0 13)) (.path 2 15 16 7 0 5)) (.branch 16 3 (.branch 16 11 (.path 14 2 1 0 11 16) (.path 11 0 1 2 3 16)) (.path 3 7 0 1 8 16))) (.branch 16 6 (.branch 16 11 (.path 2 1 0 11 16 6) (.path 11 0 1 8 6 16)) (.branch 16 7 (.path 2 1 8 6 7 16) (.path 6 7 0 1 15 16)))))) (.path 7 0 10 2 9 15))))))) (.path 9 5 0 1 15 3))) (.branch 15 6 (.branch 15 4 (.branch 15 12 (.branch 15 2 (.path 5 0 7 3 2 15) (.branch 15 9 (.path 3 7 0 1 15 9) (.branch 15 13 (.path 2 3 7 0 13 15) (.branch 15 11 (.path 2 3 7 0 11 15) (.branch 15 8 (.next ⟨1,0,10⟩ (.branch 16 2 (.branch 16 7 (.branch 16 8 (.branch 16 5 (.branch 16 13 (.branch 16 11 (.branch 16 3 (.branch 16 9 (.branch 16 4 (.branch 16 12 (.branch 16 6 (.type 16) (.path 1 10 6 7 16 5)) (.path 12 10 0 7 16 9)) (.path 4 10 0 7 16 9)) (.path 1 10 3 16 5 9)) (.path 3 10 0 5 16 8)) (.path 1 10 11 5 16 7)) (.path 13 0 10 2 16 8)) (.path 5 0 10 2 16 8)) (.path 0 10 2 16 15 8)) (.path 7 0 10 2 16 15)) (.branch 16 9 (.path 0 10 2 9 16 15) (.branch 16 3 (.branch 16 8 (.branch 16 5 (.path 2 10 0 5 16 8) (.path 5 0 1 2 3 16)) (.path 0 10 3 16 15 8)) (.branch 16 7 (.path 9 2 1 0 7 16) (.path 3 7 0 1 15 16)))))) (.next ⟨1,0,10⟩ (.branch 16 2 (.branch 16 7 (.branch 16 8 (.branch 16 5 (.branch 16 13 (.branch 16 11 (.branch 16 3 (.branch 16 9 (.branch 16 4 (.branch 16 12 (.branch 16 6 (.type 16) (.path 1 10 6 7 16 5)) (.path 12 10 0 7 16 9)) (.path 4 10 0 7 16 9)) (.path 1 10 3 16 5 9)) (.path 3 10 0 5 16 8)) (.path 1 10 11 5 16 7)) (.path 13 0 10 2 16 8)) (.path 5 0 10 2 16 8)) (.branch 16 5 (.branch 16 13 (.branch 16 11 (.path 7 16 11 10 1 8) (.path 8 1 2 16 5 11)) (.path 13 0 10 2 16 15)) (.path 5 0 10 2 16 15))) (.path 7 0 10 2 16 15)) (.branch 16 9 (.path 0 10 2 9 16 15) (.branch 16 3 (.branch 16 11 (.branch 16 8 (.branch 16 5 (.path 2 10 0 5 16 8) (.path 5 0 1 2 3 16)) (.path 3 16 11 0 1 8)) (.path 11 0 1 2 3 16)) (.branch 16 7 (.path 9 2 1 0 7 16) (.path 3 7 0 1 15 16))))))))))) (.path 0 1 15 4 3 12)) (.path 3 4 5 0 1 15)) (.branch 15 9 (.path 3 7 0 1 15 9) (.path 6 9 5 0 1 15)))) (.branch 15 8 (.branch 15 3 (.path 3 15 8 1 0 5) (.path 3 7 0 1 8 15)) (.branch 15 6 (.path 5 0 1 8 6 15) (.branch 15 9 (.path 8 1 0 5 9 15) (.branch 15 2 (.path 6 7 0 1 2 15) (.branch 15 3 (.path 5 0 1 2 3 15) (.branch 15 11 (.path 3 2 1 0 11 15) (.path 11 0 1 2 14 15))))))))))) (.path 9 11 0 1 8 14))) (.path 12 11 0 1 2 14)) (.path 4 11 0 1 2 14)) (.path 1 10 11 5 14 7)) (.path 1 2 14 13 11 5)) (.path 2 1 8 14 13 11)) (.branch 14 3 (.path 3 14 8 1 0 11) (.path 3 7 0 1 8 14))) (.branch 14 7 (.branch 14 2 (.path 8 1 2 14 13 11) (.branch 14 9 (.path 8 1 0 7 14 9) (.path 9 2 1 0 7 14))) (.branch 14 6 (.path 11 0 1 8 6 14) (.path 6 8 1 0 13 14)))))) (.path 8 1 10 11 9 13))))) (.path 4 8 1 0 13 9)) (.path 0 1 2 9 13 12))) (.branch 13 8 (.branch 13 5 (.path 9 5 13 8 1 10) (.path 5 9 2 1 8 13)) (.path 9 2 1 8 12 13)))))))) (.path 1 10 3 12 5 9)) (.path 1 2 3 12 11 5)) (.path 3 2 1 8 12 11)) (.path 8 1 2 9 11 12))) (.path 5 9 11 10 1 8)))) (.path 4 3 2 1 0 11)) (.path 7 0 1 2 9 11))) (.branch 11 5 (.branch 11 7 (.path 1 2 3 7 11 5) (.path 7 3 2 9 5 11)) (.branch 11 0 (.path 3 2 9 5 0 11) (.branch 11 7 (.path 9 2 1 0 7 11) (.branch 11 4 (.path 0 1 2 3 4 11) (.branch 11 8 (.path 3 7 0 1 8 11) (.branch 11 6 (.path 2 1 0 7 6 11) (.next ⟨2,1,10⟩ (.branch 12 9 (.branch 12 8 (.branch 12 0 (.branch 12 3 (.branch 12 5 (.branch 12 6 (.type 12) (.path 2 10 6 8 12 5)) (.path 1 10 3 12 9 5)) (.path 3 2 1 0 12 11)) (.path 0 1 2 9 12 11)) (.path 8 1 2 9 12 11)) (.branch 12 5 (.path 1 2 9 5 12 11) (.path 5 9 2 10 11 12))))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
theorem certified {V : Type*} {G : SimpleGraph V} {x : Nat → V}
    (hp : IsPkFree G 6) (profile : Profile G x) (real : Real G x 11 initial31) :
    CopsCanWinFrom G 3 (fun i => x ((⟨7,8,9⟩ : Three).atSite i)) (x 10) := by
  by_contra lose
  exact sound tree (by decide) hp profile real lose (by decide +kernel)
end IN1357Mask31


namespace IN1357Mask31

open Op606Tableau

def marks {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p0 p1 p2 y : V) (i : Nat) : V :=
  if h : i<6 then f ⟨i,h⟩ else if i=6 then r else if i=7 then p0 else
    if i=8 then p1 else if i=9 then p2 else y

theorem represent {V : Type*} (G : SimpleGraph V) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r p0 p1 p2 y : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (rp0 : G.Adj r p0) (rp1 : G.Adj r p1) (rp2 : G.Adj r p2) (ry : G.Adj r y)
    (s0 : Op606Force.sign f p0 9) (s1 : Op606Force.sign f p1 18)
    (s2 : Op606Force.sign f p2 36) (sy : Op606Force.sign f y 31)
    (n01 : ¬G.Adj p0 p1) (n02 : ¬G.Adj p0 p2) (n12 : ¬G.Adj p1 p2)
    (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2) :
    Real G (marks f r p0 p1 p2 y) 11 initial31 := by
  classical
  simp only [Op606Force.sign] at s0 s1 s2 sy
  have fr (i : Fin 6) : ¬G.Adj r (f i) := (far i).2
  have rf (i : Fin 6) : ¬G.Adj (f i) r := fun e => fr i e.symm
  have s0' (i : Fin 6) : G.Adj (f i) p0 ↔ (9:Nat).testBit i.val=true := (G.adj_comm _ _).trans (s0 i)
  have s1' (i : Fin 6) : G.Adj (f i) p1 ↔ (18:Nat).testBit i.val=true := (G.adj_comm _ _).trans (s1 i)
  have s2' (i : Fin 6) : G.Adj (f i) p2 ↔ (36:Nat).testBit i.val=true := (G.adj_comm _ _).trans (s2 i)
  have sy' (i : Fin 6) : G.Adj (f i) y ↔ (31:Nat).testBit i.val=true := (G.adj_comm _ _).trans (sy i)
  have n10 : ¬G.Adj p1 p0 := fun e => n01 e.symm
  have n20 : ¬G.Adj p2 p0 := fun e => n02 e.symm
  have n21 : ¬G.Adj p2 p1 := fun e => n12 e.symm
  have n0y : ¬G.Adj p0 y := fun e => ny0 e.symm
  have n1y : ¬G.Adj p1 y := fun e => ny1 e.symm
  have n2y : ¬G.Adj p2 y := fun e => ny2 e.symm
  have all (i j : Fin 11) : G.Adj (marks f r p0 p1 p2 y i.val) (marks f r p0 p1 p2 y j.val) ↔
      baseEdge31 i.val j.val=true := by
    fin_cases i <;> fin_cases j <;>
      simp [marks,baseEdge31,mask31,f.map_rel_iff,SimpleGraph.cycleGraph_adj',fr,rf,
        rp0,rp1,rp2,ry,rp0.symm,rp1.symm,rp2.symm,ry.symm,
        s0,s1,s2,sy,s0',s1',s2',sy',n01,n02,n12,n10,n20,n21,ny0,ny1,ny2,n0y,n1y,n2y] <;>
      first | exact s0 _ | exact s1 _ | exact s2 _ | exact sy _ | exact s0' _ | exact s1' _ | exact s2' _ | exact sy' _ | decide
  intro i j b e
  unfold initial31 at e
  split at e
  next bounds =>
    obtain ⟨hi,hj⟩ := bounds
    cases Option.some.inj e
    exact ⟨hi,hj,all ⟨i,hi⟩ ⟨j,hj⟩⟩
  next => contradiction

end IN1357Mask31

theorem pk_free_six_hole_mask31_independent_gate_chase_under_original_loss {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r p0 p1 p2 y : V)
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r)
    (rp0 : G.Adj r p0) (rp1 : G.Adj r p1) (rp2 : G.Adj r p2) (ry : G.Adj r y)
    (s0 : Op606Force.sign f p0 9) (s1 : Op606Force.sign f p1 18)
    (s2 : Op606Force.sign f p2 36) (sy : Op606Force.sign f y 31)
    (n01 : ¬G.Adj p0 p1) (n02 : ¬G.Adj p0 p2) (n12 : ¬G.Adj p1 p2)
    (ny0 : ¬G.Adj y p0) (ny1 : ¬G.Adj y p1) (ny2 : ¬G.Adj y p2) :
    CopsCanWinFrom G 3 ![p0,p1,p2] y := by
  let x := IN1357Mask31.marks f r p0 p1 p2 y
  have profile : IN1357Mask31Kernel.Profile G x := by
    intro z e
    have e' : G.Adj r z := by simpa [x,IN1357Mask31.marks] using e
    obtain ⟨m,hm,hs⟩ := IN1357Profile31.from_loss G hc hp f r far single lose z e'
    refine ⟨m,hm,?_⟩
    intro i
    simpa [x,IN1357Mask31.marks,i.isLt] using hs i
  have real := IN1357Mask31.represent G f r p0 p1 p2 y far rp0 rp1 rp2 ry s0 s1 s2 sy
    n01 n02 n12 ny0 ny1 ny2
  have pos : (fun i : Fin 3 => x ((⟨7,8,9⟩ : Op606Tableau.Three).atSite i)) = ![p0,p1,p2] := by
    funext i
    fin_cases i <;> rfl
  have result := IN1357Mask31.certified hp profile real
  rw [pos] at result
  simpa [x,IN1357Mask31.marks] using result
