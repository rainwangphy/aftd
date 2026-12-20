import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedFarRegionOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleFourSiteGateComplete
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeMiddleHoleLossRequiresNearTriple
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Bit

/-!
# pk_free_middle_hole_loss_requires_both_alternating_triples

Topic: graphs   Node: ac5ec024be67

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Continuations of the middle-hole argument using the guarded-subdivision checker. Experiments 70382, 70387, 70419, 70420.

In a connected graph without an induced path on k vertices, k at least eight, suppose the cops occupying cycle positions 2 and 4 through k minus one lose against a robber y whose neighbors on an induced k-cycle are exactly 0, 1 and 3. Then there are two neighbors of y. One sees just 1, 3 and k minus one on the cycle and is a losing reply when the last cop moves to 0. The other sees just 0, 2 and 4 and is a losing reply when the cops at 2 and 4 move to 1 and 3, with the other cops stationary in each case.
-/

namespace Op606Guard
open Op606Rotation
variable {V : Type*} {G : SimpleGraph V} {k : Nat}

theorem region (f : SimpleGraph.cycleGraph k ↪g G) (r : V)
    (off : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) :
    ∃ R : Set V, r∈R ∧ (G.induce R).Preconnected ∧
    (∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i)) ∧
    ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i) := by
  let U : Set V := {x | ∀ i, x≠f i ∧ ¬G.Adj x (f i)}
  let a : U := ⟨r,off⟩
  let R : Set V := {x | ∃ hx : x∈U, (G.induce U).Reachable a ⟨x,hx⟩}
  have hr : r∈R := ⟨off,.refl _⟩
  have far (x) (hx : x∈R) : x∈U := hx.choose
  refine ⟨R,hr,?_,far,?_⟩
  · have lift {x y : U} (p : (G.induce U).Walk x y) (hx : x.val∈R) (hy : y.val∈R) :
        (G.induce R).Reachable ⟨x.val,hx⟩ ⟨y.val,hy⟩ := by
      induction p with
      | nil => exact .refl _
      | @cons x y z e tail ih =>
        have h : y.val∈R := ⟨y.property,hx.choose_spec.trans e.reachable⟩
        have edge : (G.induce R).Adj ⟨x.val,hx⟩ ⟨y.val,h⟩ := e
        exact edge.reachable.trans (ih h hy)
    have path (v : R) : (G.induce R).Reachable ⟨r,hr⟩ v :=
      lift v.property.choose_spec.some hr v.property
    exact fun v w => (path v).symm.trans (path w)
  · rintro q out ⟨x,hx,e⟩
    by_contra! miss
    have h : q∈U := fun i => ⟨fun eq => (far x hx i).2 (eq ▸ e),miss i⟩
    have edge : (G.induce U).Adj ⟨x,far x hx⟩ ⟨q,h⟩:=e
    exact out ⟨h,hx.choose_spec.trans edge.reachable⟩

theorem restore (hc : G.Connected) [NeZero k] (hk : 8 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (r : V) (off : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (g : V) (hit : ∃ i, G.Adj g (f i)) (narrow : ∀ i, G.Adj g (f i) → i.val<4)
    (near : G.Adj g r) (C D : Fin (k-3) → V) (s : Fin k)
    (step : ∀ i, D i=C i ∨ G.Adj (C i) (D i))
    (cover : ∀ i, ∃ j, D j=block (turn f s) i) :
    CopsCanWinFrom G (k-3) C r := by
  obtain ⟨R,hr,conn,far,boundary⟩:=region f r off
  have apart (i) : g≠f i := fun e => (off i).2 (e ▸ near.symm)
  have full:=pk_free_hole_four_site_gate_complete G (by omega) hp f R conn far g apart
    hit narrow ⟨r,hr,near⟩
  have far' (x) (hx : x∈R) i : x≠turn f s i ∧ ¬G.Adj x (turn f s i):=far x hx (i+s)
  have boundary' (q) (out : q∉R) (touch : ∃ x∈R, G.Adj x q) : ∃ i, G.Adj q (turn f s i) := by
    obtain ⟨j,hj⟩:=boundary q out touch
    exact ⟨j-s,by change G.Adj q (f (j-s+s));rwa [sub_add_cancel]⟩
  have inj : Function.Injective (block (turn f s)) := by
    intro i j e
    unfold block at e
    have:=congrArg Fin.val ((turn f s).injective e)
    exact Fin.ext (Nat.add_right_cancel this)
  refine .step C r D step ?_
  intro y mv
  apply rearrange inj cover
  by_cases hy : y∈R
  · exact pk_free_hole_dominated_far_region_of_length_at_least_eight G hc hk hp (turn f s) R conn
      far' boundary' ⟨g,fun z hz => .inr (full z hz)⟩ y hy
  have edge:=mv.resolve_left (fun e => hy (e ▸ hr))
  obtain ⟨i,h⟩:=boundary_cover (by omega) hp (turn f s) (far' _ hr) edge (boundary' y hy ⟨r,hr,edge⟩)
  exact covered_win ⟨i,.inr h⟩

theorem encode (n : Nat) (P : Nat → Prop) : ∃ m : Nat, m<2^n ∧ ∀ i, i<n → (P i ↔ m.testBit i=true) := by
  classical
  induction n generalizing P with
  | zero => exact ⟨0,by decide,by intro i hi;omega⟩
  | succ n ih =>
    obtain ⟨m,hm,em⟩:=ih (fun i => P (i+1))
    refine ⟨Nat.bit (decide (P 0)) m,?_,?_⟩
    · rw [pow_succ]
      cases decide (P 0) <;> simp only [Nat.bit_false,Nat.bit_true] <;> omega
    rintro (_|i) hi
    · simp [Nat.testBit_bit_zero]
    · rw [Nat.testBit_bit_succ]; exact em _ (by omega)
end Op606Guard

namespace Op606Guard.Paired
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
def data := mark (initial 8) 8 11
def right : Team 8 := ![0,2,4,5,6]
def left : Team 8 := ![1,3,5,6,7]
namespace Shape266
def sub0 : Cert 8 := (.branch 12 7 (.path ![2, 3, 4, 10, 11, 12, 7, 6] 7 true) (.branch 12 0 (.path ![3, 4, 10, 11, 12, 0, 7, 6] 7 true) (.branch 12 5 (.branch 12 9 (.path ![0, 7, 6, 5, 12, 9, 3, 2] 2 true) (.path ![0, 7, 6, 5, 12, 11, 10, 9] 2 true)) (.path ![0, 7, 6, 5, 4, 10, 11, 12] 2 true))))
def sub1 : Cert 8 := (.branch 11 7 (.path ![3, 2, 1, 10, 11, 7, 6, 5] 6 true) (.branch 11 0 (.branch 11 9 (.path ![5, 6, 7, 0, 11, 9, 3, 2] 0 false) (.path ![2, 3, 9, 10, 11, 0, 7, 6] 7 true)) (.branch 11 4 (.path ![11, 4, 3, 2, 1, 0, 7, 6] 7 true) (.branch 11 9 (.path ![4, 5, 6, 7, 0, 1, 9, 11] 1 false) (.next ![10, 2, 3, 4, 6] 8 sub0)))))
def sub2 : Cert 8 := (.branch 10 5 (.path ![0, 7, 6, 5, 10, 9, 3, 2] 2 true) (.branch 10 4 (.branch 10 1 (.next ![1, 2, 3, 5, 6] 3 sub1) (.path ![10, 4, 3, 2, 1, 0, 7, 6] 7 true)) (.path ![0, 7, 6, 5, 4, 3, 9, 10] 2 true)))
def tree : Cert 8 := (.next ![0, 2, 3, 6, 7] 3 sub2)
end Shape266
namespace Shape386
def sub0 : Cert 8 := (.branch 14 4 (.path ![1, 9, 7, 12, 13, 14, 4, 5] 7 false) (.branch 14 3 (.path ![9, 7, 12, 13, 14, 3, 4, 5] 7 false) (.branch 14 6 (.branch 14 0 (.path ![9, 1, 0, 14, 6, 5, 4, 3] 4 true) (.path ![1, 0, 12, 13, 14, 6, 5, 4] 5 true)) (.path ![3, 4, 5, 6, 7, 12, 13, 14] 2 false))))
def sub1 : Cert 8 := (.branch 13 4 (.path ![6, 5, 4, 13, 12, 2, 1, 9] 0 true) (.branch 13 3 (.branch 13 0 (.path ![9, 1, 0, 13, 3, 4, 5, 6] 6 false) (.path ![1, 0, 12, 13, 3, 4, 5, 6] 6 false)) (.branch 13 7 (.path ![1, 2, 3, 4, 5, 6, 7, 13] 4 false) (.branch 13 0 (.path ![6, 5, 4, 3, 2, 1, 0, 13] 0 true) (.next ![1, 9, 12, 5, 7] 8 sub0)))))
def sub2 : Cert 8 := (.branch 14 3 (.branch 14 10 (.branch 14 0 (.branch 14 12 (.path ![1, 9, 7, 12, 14, 3, 4, 5] 7 false) (.branch 14 11 (.path ![9, 7, 12, 11, 14, 3, 4, 5] 7 false) (.path ![11, 12, 7, 0, 14, 3, 4, 5] 7 false))) (.path ![1, 0, 7, 10, 14, 3, 4, 5] 7 false)) (.path ![10, 9, 1, 13, 14, 3, 4, 5] 7 false)) (.branch 14 6 (.path ![3, 4, 5, 6, 14, 13, 1, 9] 2 false) (.branch 14 2 (.path ![4, 5, 6, 7, 9, 1, 2, 14] 1 false) (.path ![6, 5, 4, 3, 2, 1, 13, 14] 0 true))))
def sub3 : Cert 8 := (.branch 14 3 (.branch 14 0 (.path ![11, 12, 7, 0, 14, 3, 4, 5] 7 false) (.path ![0, 7, 12, 13, 14, 3, 4, 5] 7 false)) (.branch 14 6 (.path ![3, 4, 5, 6, 14, 13, 12, 11] 2 false) (.path ![3, 4, 5, 6, 7, 12, 13, 14] 2 false)))
def sub4 : Cert 8 := (.branch 13 6 (.path ![4, 5, 6, 13, 12, 2, 10, 9] 1 false) (.branch 13 3 (.branch 13 11 (.path ![6, 5, 4, 3, 13, 11, 10, 9] 0 true) (.path ![6, 5, 4, 3, 13, 12, 11, 10] 0 true)) (.branch 13 11 (.path ![6, 5, 4, 3, 2, 10, 11, 13] 0 true) (.branch 13 0 (.path ![0, 13, 12, 2, 3, 4, 5, 6] 6 false) (.branch 13 1 (.next ![1, 7, 9, 4, 5] 8 sub2) (.branch 13 7 (.path ![13, 7, 0, 1, 2, 3, 4, 5] 7 false) (.next ![12, 7, 11, 4, 5] 8 sub3)))))))
def sub5 : Cert 8 := (.branch 12 6 (.path ![1, 9, 10, 11, 12, 6, 5, 4] 5 true) (.branch 12 3 (.path ![1, 9, 10, 11, 12, 3, 4, 5] 7 false) (.branch 12 7 (.branch 12 2 (.branch 12 0 (.next ![1, 9, 2, 5, 6] 4 sub1) (.next ![2, 9, 10, 4, 5] 8 sub4)) (.path ![1, 2, 3, 4, 5, 6, 7, 12] 4 false)) (.path ![3, 4, 5, 6, 7, 10, 11, 12] 2 false))))
def sub6 : Cert 8 := (.branch 11 6 (.path ![0, 1, 2, 10, 11, 6, 5, 4] 5 true) (.branch 11 3 (.branch 11 9 (.path ![0, 1, 9, 11, 3, 4, 5, 6] 6 false) (.path ![0, 1, 9, 10, 11, 3, 4, 5] 7 false)) (.branch 11 7 (.path ![11, 7, 0, 1, 2, 3, 4, 5] 7 false) (.branch 11 9 (.path ![6, 5, 4, 3, 2, 1, 9, 11] 0 true) (.next ![1, 9, 10, 4, 5] 8 sub5)))))
def sub7 : Cert 8 := (.branch 10 6 (.path ![0, 1, 9, 10, 6, 5, 4, 3] 4 true) (.branch 10 2 (.branch 10 7 (.next ![0, 1, 2, 4, 5] 8 sub6) (.path ![4, 5, 6, 7, 0, 1, 2, 10] 1 false)) (.path ![6, 5, 4, 3, 2, 1, 9, 10] 0 true)))
def tree : Cert 8 := (.next ![0, 1, 3, 4, 5] 4 sub7)
end Shape386
def rightTree (m : Nat) : Cert 8 :=
  if m=266 then Shape266.tree else
  if m=386 then Shape386.tree else
  if m=258 then .path ![3,4,5,6,7,0,1,9] 2 false else
  if m=264 then .path ![1,0,7,6,5,4,3,9] 3 true else
  if m=384 then .path ![1,2,3,4,5,6,7,9] 4 false else
  if m=392 then .path ![2,1,8,9,7,6,5,4] 5 true else
  .path ![0,1,2,3,4,5,6,7] 5 false

theorem rightChecked : ∀ n : Fin 512, n.val.testBit 8=true →
    (∀ j, n.val.testBit (right j)=false) → n.val≠256 → n.val≠394 →
    check 5 (rightTree n.val) (mark data 9 n.val) 10 right 9=true := by decide +kernel
namespace Shape261
def sub0 : Cert 8 := (.branch 12 4 (.path ![1, 0, 7, 10, 11, 12, 4, 5] 7 false) (.branch 12 3 (.path ![0, 7, 10, 11, 12, 3, 4, 5] 7 false) (.branch 12 6 (.branch 12 9 (.path ![1, 0, 9, 12, 6, 5, 4, 3] 4 true) (.path ![1, 0, 9, 10, 11, 12, 6, 5] 6 true)) (.path ![3, 4, 5, 6, 7, 10, 11, 12] 2 false))))
def sub1 : Cert 8 := (.branch 11 4 (.path ![0, 1, 2, 10, 11, 4, 5, 6] 6 false) (.branch 11 3 (.branch 11 9 (.path ![1, 0, 9, 11, 3, 4, 5, 6] 6 false) (.path ![1, 0, 9, 10, 11, 3, 4, 5] 7 false)) (.branch 11 7 (.path ![11, 7, 0, 1, 2, 3, 4, 5] 7 false) (.branch 11 9 (.path ![3, 4, 5, 6, 7, 0, 9, 11] 2 false) (.next ![0, 10, 5, 7, 1] 8 sub0)))))
def sub2 : Cert 8 := (.branch 10 6 (.path ![1, 0, 9, 10, 6, 5, 4, 3] 4 true) (.branch 10 7 (.branch 10 2 (.next ![0, 2, 5, 6, 1] 3 sub1) (.path ![10, 7, 0, 1, 2, 3, 4, 5] 7 false)) (.path ![3, 4, 5, 6, 7, 0, 9, 10] 2 false)))
def tree : Cert 8 := (.next ![1, 3, 4, 5, 0] 3 sub2)
end Shape261
namespace Shape276
def sub0 : Cert 8 := (.branch 14 7 (.path ![2, 9, 4, 12, 13, 14, 7, 6] 7 true) (.branch 14 0 (.path ![9, 4, 12, 13, 14, 0, 7, 6] 7 true) (.branch 14 5 (.branch 14 3 (.path ![0, 7, 6, 5, 14, 3, 2, 9] 2 true) (.path ![0, 7, 6, 5, 14, 13, 12, 3] 2 true)) (.path ![0, 7, 6, 5, 4, 12, 13, 14] 2 true))))
def sub1 : Cert 8 := (.branch 13 7 (.path ![5, 6, 7, 13, 12, 1, 2, 9] 0 false) (.branch 13 0 (.branch 13 3 (.path ![5, 6, 7, 0, 13, 3, 2, 9] 0 false) (.path ![5, 6, 7, 0, 13, 12, 3, 2] 0 false)) (.branch 13 4 (.path ![2, 1, 0, 7, 6, 5, 4, 13] 4 true) (.branch 13 3 (.path ![5, 6, 7, 0, 1, 2, 3, 13] 0 false) (.next ![2, 12, 9, 4, 6] 8 sub0)))))
def sub2 : Cert 8 := (.branch 14 7 (.branch 14 10 (.branch 14 3 (.branch 14 12 (.path ![5, 6, 7, 14, 12, 1, 2, 9] 0 false) (.path ![12, 1, 2, 3, 14, 7, 6, 5] 6 true)) (.path ![3, 2, 1, 10, 14, 7, 6, 5] 6 true)) (.path ![5, 6, 7, 14, 13, 2, 1, 10] 0 false)) (.branch 14 0 (.path ![5, 6, 7, 0, 14, 13, 2, 9] 0 false) (.path ![5, 6, 7, 0, 1, 2, 13, 14] 0 false)))
def sub3 : Cert 8 := (.branch 14 7 (.path ![2, 9, 4, 12, 13, 14, 7, 6] 7 true) (.branch 14 0 (.path ![9, 4, 12, 13, 14, 0, 7, 6] 7 true) (.branch 14 5 (.branch 14 11 (.branch 14 10 (.path ![0, 7, 6, 5, 14, 10, 9, 2] 2 true) (.path ![0, 7, 6, 5, 14, 11, 10, 9] 2 true)) (.path ![0, 7, 6, 5, 14, 13, 12, 11] 2 true)) (.path ![0, 7, 6, 5, 4, 12, 13, 14] 2 true))))
def sub4 : Cert 8 := (.branch 13 7 (.path ![5, 6, 7, 13, 12, 1, 10, 9] 0 false) (.branch 13 0 (.branch 13 11 (.path ![5, 6, 7, 0, 13, 11, 10, 9] 0 false) (.path ![5, 6, 7, 0, 13, 12, 11, 10] 0 false)) (.branch 13 11 (.path ![5, 6, 7, 0, 1, 10, 11, 13] 0 false) (.branch 13 3 (.path ![3, 13, 12, 1, 0, 7, 6, 5] 6 true) (.branch 13 2 (.next ![2, 1, 9, 5, 6] 8 sub2) (.branch 13 4 (.path ![13, 4, 3, 2, 1, 0, 7, 6] 7 true) (.next ![2, 12, 9, 4, 6] 8 sub3)))))))
def sub5 : Cert 8 := (.branch 12 7 (.path ![2, 9, 10, 11, 12, 7, 6, 5] 6 true) (.branch 12 0 (.path ![2, 9, 10, 11, 12, 0, 7, 6] 7 true) (.branch 12 4 (.branch 12 1 (.branch 12 3 (.next ![2, 1, 9, 5, 6] 8 sub1) (.next ![9, 1, 10, 5, 6] 8 sub4)) (.path ![2, 1, 0, 7, 6, 5, 4, 12] 4 true)) (.path ![0, 7, 6, 5, 4, 10, 11, 12] 2 true))))
def sub6 : Cert 8 := (.branch 11 0 (.path ![2, 3, 4, 10, 11, 0, 7, 6] 7 true) (.branch 11 5 (.branch 11 9 (.path ![0, 7, 6, 5, 11, 9, 2, 3] 2 true) (.path ![0, 7, 6, 5, 11, 10, 9, 2] 2 true)) (.branch 11 1 (.path ![3, 4, 5, 6, 7, 0, 1, 11] 2 false) (.branch 11 9 (.path ![5, 6, 7, 0, 1, 2, 9, 11] 0 false) (.next ![9, 2, 10, 5, 6] 3 sub5)))))
def sub7 : Cert 8 := (.branch 10 0 (.path ![5, 6, 7, 0, 10, 9, 2, 3] 0 false) (.branch 10 1 (.branch 10 4 (.next ![2, 3, 4, 6, 7] 8 sub6) (.path ![3, 4, 5, 6, 7, 0, 1, 10] 2 false)) (.path ![5, 6, 7, 0, 1, 2, 9, 10] 0 false)))
def tree : Cert 8 := (.next ![2, 3, 5, 6, 7] 8 sub7)
end Shape276
def leftTree (m : Nat) : Cert 8 :=
  if m=261 then Shape261.tree else
  if m=276 then Shape276.tree else
  if m=257 then .path ![2,3,4,5,6,7,0,9] 3 false else
  if m=260 then .path ![0,7,6,5,4,3,2,9] 2 true else
  if m=272 then .path ![2,1,0,7,6,5,4,9] 4 true else
  if m=273 then .path ![2,1,8,9,4,5,6,7] 5 false else
  .path ![0,1,2,3,4,5,6,7] 5 false

theorem leftChecked : ∀ n : Fin 512, n.val.testBit 8=true →
    (∀ j, n.val.testBit (left j)=false) → n.val≠256 → n.val≠277 →
    check 5 (leftTree n.val) (mark data 9 n.val) 10 left 9=true := by decide +kernel
end Op606Guard.Paired

namespace Op606Guard.Paired
open Op606Rotation
set_option maxHeartbeats 3800000
variable {V : Type*} {G : SimpleGraph V} {k t : Nat}

theorem force (hc : G.Connected) [NeZero (8+t)] (hp : IsPkFree G (8+t))
    (f : SimpleGraph.cycleGraph (8+t) ↪g G) (y : V)
    (profile : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (z : V) (yz : G.Adj y z) (C D : Fin (8+t-3) → V) (angle : Fin (8+t))
    (restoreStep : ∀ i, D i=C i ∨ G.Adj (C i) (D i))
    (blockCover : ∀ i, ∃ j, D j=block (turn f angle) i)
    (lose : ¬CopsCanWinFrom G (8+t-3) C z)
    (q : Team 8) (valid : ∀ i, q i<8) (inj : ∀ i j, q i=q j → i=j)
    (covers : ∀ i, ∃ j, C j=f (place t 5 ⟨q i,valid i⟩))
    (guards : ∀ i : Fin t, ∃ j, C j=fill f 5 (by decide) i)
    (wanted : Nat) (T : Nat → Cert 8)
    (ok : ∀ n : Fin 512, n.val.testBit 8=true → (∀ j, n.val.testBit (q j)=false) →
       n.val≠256 → n.val≠wanted → check 5 (T n.val) (mark data 9 n.val) 10 q 9=true) :
    ∀ i, G.Adj z (f i) ↔ ∃ j : Fin 8, place t 5 j=i ∧ wanted.testBit j.val=true := by
  have hk : 8 ≤ 8+t:=by omega
  have safe (j) : ¬G.Adj z (C j) := fun e => lose (covered_win ⟨j,.inr e.symm⟩)
  have tail (i : Fin t) : ¬G.Adj z (fill f 5 (by decide) i) := by
    obtain ⟨j,e⟩:=guards i
    rw [←e];exact safe j
  let base:=sites 5 f (by decide)
  let x:=Function.update base 8 y
  have init:=start 5 f (by decide) (by decide)
  have h : View 5 f x 9 data := by
    apply init.marked 11
    · intro j e
      have h:=(profile _).mp e
      dsimp [fill] at h;omega
    intro i
    have bit : ∀ j : Fin 8, (11:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=1 ∨ j.val=3 := by decide
    rw [bit,init.base _ i.isLt,profile]
    dsimp [place];split_ifs <;> omega
  obtain ⟨m,hm,bits⟩:=encode 9 (fun i => G.Adj z (x i))
  have upper : m.testBit 8=true := by
    apply (bits 8 (by decide)).mp
    rw [show x 8=y from Function.update_self ..];exact yz.symm
  have clear (u) : m.testBit (q u)=false := by
    obtain ⟨j,eq⟩:=covers u
    apply Bool.eq_false_iff.mpr
    change ¬m.testBit (q u)=true
    rw [←bits (q u) (by have:=valid u;omega), h.base _ (valid u),←eq]
    exact safe j
  have desc (i) : G.Adj z (f i) ↔ ∃ j : Fin 8, place t 5 j=i ∧ m.testBit j.val=true := by
    have back (j : Fin 8) : G.Adj z (f (place t 5 j)) ↔ m.testBit j.val=true := by
      rw [←h.base _ j.isLt];exact bits _ (by have:=j.isLt;omega)
    constructor
    · intro e
      suffices ∃ j : Fin 8, place t 5 j=i by
        obtain ⟨j,rfl⟩:=this; exact ⟨j,rfl,(back _).mp e⟩
      have hi:=i.isLt
      by_cases low : i.val ≤ 5
      · exact ⟨⟨i.val,by omega⟩,by apply Fin.ext;dsimp [place];split <;> omega⟩
      by_cases high : 6+t ≤ i.val
      · exact ⟨⟨i.val-t,by omega⟩,by apply Fin.ext;dsimp [place];split <;> omega⟩
      let j : Fin t:=⟨i.val-6,by omega⟩
      have pos : fill f 5 (by decide) j=f i := by
        unfold fill;congr 1;apply Fin.ext;dsimp [j];omega
      exact (tail j (pos.symm ▸ e)).elim
    · rintro ⟨j,rfl,r⟩;exact (back j).mpr r
  have nonzero : m≠256 := by
    rintro rfl
    have never (i) : ¬G.Adj z (f i) := by
      rw [desc]
      rintro ⟨j,_,v⟩
      exact (show ∀ j : Fin 8, ¬(256:Nat).testBit j.val=true by decide) j v
    have off (i : Fin (8+t)) : z≠f i ∧ ¬G.Adj z (f i) := by
      refine ⟨?_,never i⟩
      intro eq
      let j : Fin (8+t) := ⟨if i.val=0 then 1 else i.val-1,by have:=i.isLt;split <;> omega⟩
      apply never j
      rw [eq,f.map_rel_iff,Op606Long.cycle_adjacency (by omega)]
      dsimp [j,Op606Long.cyclic];split <;> omega
    exact lose (restore hc hk hp f z off y ⟨⟨0,by omega⟩,(profile _).mpr (.inl rfl)⟩
      (fun i e => by have:=(profile i).mp e;omega) yz C D angle restoreStep blockCover)
  by_cases e : m=wanted
  · rwa [←e]
  exfalso
  let X:=Function.update x 9 z
  have h' : View 5 f X 10 (mark data 9 m):= h.marked m tail (fun i => bits _ i.isLt)
  apply lose
  refine rearrange (h'.injective q valid (fun {i j} => inj i j)) ?_ ?_
  · intro i
    rcases parts h'.size i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [named,h'.base _ (valid j)];exact covers _
    · rw [guard];exact guards _
  · by_contra l
    apply sound (T m) hp h' _ (ok ⟨m,hm⟩ upper clear nonzero e)
    unfold Loss
    rw [show X 9=z from Function.update_self ..]
    exact l
end Op606Guard.Paired

namespace Op606Guard.Paired
open Op606Rotation
set_option maxHeartbeats 3000000
variable {V : Type*} {G : SimpleGraph V} {k t : Nat}

def first (hk : 8 ≤ k) (f : SimpleGraph.cycleGraph k ↪g G) (i : Fin (k-3)) :=
  if i.val=0 then f ⟨2,by omega⟩ else block f i

def clockwise (hk : 8 ≤ k) (f : SimpleGraph.cycleGraph k ↪g G) (i : Fin (k-3)) :=
  if i.val=0 then f ⟨2,by omega⟩ else if i.val+1=k-3 then f ⟨0,by omega⟩ else block f i

def counter (hk : 8 ≤ k) (f : SimpleGraph.cycleGraph k ↪g G) (i : Fin (k-3)) :=
  if i.val=0 then f ⟨1,by omega⟩ else if i.val=1 then f ⟨3,by omega⟩ else block f i

theorem evade {c : Nat} {C D : Fin c → V} {y : V} (lose : ¬CopsCanWinFrom G c C y)
    (step : ∀ i, D i=C i ∨ G.Adj (C i) (D i)) (hit : ∃ i, G.Adj y (D i)) :
    ∃ z, G.Adj y z ∧ ¬CopsCanWinFrom G c D z := by
  by_contra! safe
  apply lose
  refine .step _ _ D step ?_
  intro z mv
  rcases mv with rfl|e
  · obtain ⟨i,hi⟩:=hit; exact covered_win ⟨i,.inr hi.symm⟩
  exact safe z e

theorem east (hc : G.Connected) [NeZero (8+t)] (hk : 8≤8+t) (hp : IsPkFree G (8+t))
    (f : SimpleGraph.cycleGraph (8+t) ↪g G) (y : V)
    (profile : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (lose : ¬CopsCanWinFrom G (8+t-3) (first hk f) y) :
    ∃ z, G.Adj y z ∧ (∀ i, G.Adj z (f i) ↔ i.val=1 ∨ i.val=3 ∨ i.val+1=8+t) ∧
       ¬CopsCanWinFrom G (8+t-3) (clockwise hk f) z := by
  obtain ⟨z,yz,l⟩:=evade (D:=clockwise hk f) lose (by
    intro i
    unfold clockwise first block
    split_ifs <;> try exact .inl rfl
    right
    rw [f.map_rel_iff,Op606Long.cycle_adjacency (by omega)]
    dsimp [Op606Long.cyclic];omega) (by
      refine ⟨⟨8+t-4,by omega⟩,?_⟩
      unfold clockwise
      dsimp
      split_ifs <;> try omega
      exact (profile _).mpr (.inl rfl))
  have find (u : Fin (8+t)) (hu : u.val≠1 ∧ u.val≠3 ∧ u.val+1≠8+t) :
      ∃ j, clockwise hk f j=f u := by
    refine ⟨⟨if u.val=0 then 8+t-4 else u.val-3,by have:=u.isLt;split <;> omega⟩,?_⟩
    unfold clockwise block
    dsimp only
    split_ifs <;> apply congrArg f <;> apply Fin.ext <;> dsimp <;> omega
  have pr:=force hc hp f y profile z yz _ (block f) 0 (by
    intro i
    unfold clockwise block
    split_ifs <;> try exact .inl rfl
    all_goals
      right
      rw [f.map_rel_iff,Op606Long.cycle_adjacency (by omega)]
      dsimp [Op606Long.cyclic];omega)
    (fun i => ⟨i,by simp [block,turn]⟩) l right (by decide) (by decide) (by
      intro i
      apply find
      have:=(show ∀ i, right i≠1 ∧ right i≠3 ∧ right i<7 by decide) i
      dsimp [place];split <;> omega)
    (by intro i;unfold fill;apply find;have:=i.isLt;dsimp;omega) 394 rightTree rightChecked
  refine ⟨z,yz,?_,l⟩
  intro i;rw [pr]
  have bits : ∀ j : Fin 8, (394:Nat).testBit j.val=true ↔ j.val=1 ∨ j.val=3 ∨ j.val=7 := by decide
  simp only [bits,Fin.ext_iff,place]
  constructor
  · rintro ⟨j,h,H⟩;split at h <;> omega
  · rintro (h|h|h)
    · exact ⟨⟨1,by decide⟩,by dsimp;omega,by decide⟩
    · exact ⟨⟨3,by decide⟩,by dsimp;omega,by decide⟩
    · exact ⟨⟨7,by decide⟩,by dsimp;omega,by decide⟩

theorem west (hc : G.Connected) [NeZero (8+t)] (hk : 8≤8+t) (hp : IsPkFree G (8+t))
    (f : SimpleGraph.cycleGraph (8+t) ↪g G) (y : V)
    (profile : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (lose : ¬CopsCanWinFrom G (8+t-3) (first hk f) y) :
    ∃ z, G.Adj y z ∧ (∀ i, G.Adj z (f i) ↔ i.val=0 ∨ i.val=2 ∨ i.val=4) ∧
       ¬CopsCanWinFrom G (8+t-3) (counter hk f) z := by
  obtain ⟨z,yz,l⟩:=evade (D:=counter hk f) lose (by
    intro i
    unfold counter first block
    split_ifs <;> try exact .inl rfl
    all_goals
      right
      rw [f.map_rel_iff,Op606Long.cycle_adjacency (by omega)]
      dsimp [Op606Long.cyclic];omega) ⟨⟨0,by omega⟩,(profile ⟨1,by omega⟩).mpr (.inr (.inl rfl))⟩
  have find (u : Fin (8+t)) (hu : u.val≠0 ∧ u.val≠2 ∧ u.val≠4) :
      ∃ j, counter hk f j=f u := by
    refine ⟨⟨if u.val=3 then 1 else u.val-3,by have:=u.isLt;split <;> omega⟩,?_⟩
    unfold counter block
    dsimp only
    split_ifs <;> apply congrArg f <;> apply Fin.ext <;> dsimp <;> try omega
    all_goals contradiction
  let D : Fin (8+t-3) → V := fun i => if i.val=0 then f ⟨0,by omega⟩ else block f i
  let a : Fin (8+t):=⟨1,by omega⟩
  have pr:=force hc hp f y profile z yz _ D a (by
    intro i
    unfold counter D block
    split_ifs <;> try exact .inl rfl
    all_goals
      right
      rw [f.map_rel_iff,Op606Long.cycle_adjacency (by omega)]
      dsimp [Op606Long.cyclic];omega)
    (by
      intro i
      have hi:=i.isLt
      refine ⟨⟨if i.val+4=8+t then 0 else i.val+1,by split <;>omega⟩,?_⟩
      unfold D block
      change _=f (⟨i.val+3,by omega⟩+a)
      split_ifs <;> apply congrArg f <;> apply Fin.ext <;> rw [Fin.val_add] <;> dsimp [a]
      all_goals try rw [Nat.mod_eq_of_lt (by omega)]
      all_goals try rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      all_goals try omega
      all_goals contradiction)
    l left (by decide) (by decide) (by
      intro i
      apply find
      have:=(show ∀ i, left i≠0 ∧ left i≠2 ∧ left i≠4 by decide) i
      dsimp [place];split <;> omega)
    (by intro i;unfold fill;apply find;have:=i.isLt;dsimp;omega) 277 leftTree leftChecked
  refine ⟨z,yz,?_,l⟩
  intro i;rw [pr]
  have bits : ∀ j : Fin 8, (277:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=2 ∨ j.val=4 := by decide
  simp only [bits,Fin.ext_iff,place]
  constructor
  · rintro ⟨j,h,H⟩;split at h <;> omega
  · rintro (h|h|h)
    · exact ⟨⟨0,by decide⟩,by dsimp;omega,by decide⟩
    · exact ⟨⟨2,by decide⟩,by dsimp;omega,by decide⟩
    · exact ⟨⟨4,by decide⟩,by dsimp;omega,by decide⟩
end Op606Guard.Paired

theorem pk_free_middle_hole_loss_requires_both_alternating_triples {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} (hk : 8 ≤ k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (y : V)
    (profile : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (lose : ¬ CopsCanWinFrom G (k-3) (fun i => if i.val=0 then f ⟨2,by omega⟩ else Op606Rotation.block f i) y) :
    (∃ z, G.Adj y z ∧ (∀ i, G.Adj z (f i) ↔ i.val=1 ∨ i.val=3 ∨ i.val+1=k) ∧
      ¬ CopsCanWinFrom G (k-3) (fun i => if i.val=0 then f ⟨2,by omega⟩
        else if i.val+1=k-3 then f ⟨0,by omega⟩ else Op606Rotation.block f i) z) ∧
    (∃ w, G.Adj y w ∧ (∀ i, G.Adj w (f i) ↔ i.val=0 ∨ i.val=2 ∨ i.val=4) ∧
      ¬ CopsCanWinFrom G (k-3) (fun i => if i.val=0 then f ⟨1,by omega⟩
        else if i.val=1 then f ⟨3,by omega⟩ else Op606Rotation.block f i) w) := by
  obtain ⟨t,rfl⟩ : ∃ t, k=8+t := ⟨k-8,by omega⟩
  letI : NeZero (8+t):=⟨by omega⟩
  exact ⟨Op606Guard.Paired.east hc hk hp f y profile lose, Op606Guard.Paired.west hc hk hp f y profile lose⟩
