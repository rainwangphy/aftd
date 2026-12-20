import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedFarRegionOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleFourSiteGateComplete
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeMiddleHoleNearLossBlocksAlternatingExit
import AFTD.Kb.Tcs.PkFreeMiddleHoleLossRequiresBothAlternatingTriples
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.Bit

/-!
# pk_free_middle_hole_near_loss_forces_rotated_endpoints

Topic: graphs   Node: 96eede772461

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Continuations of the middle-hole argument using the guarded-subdivision checker. Experiments 70468, 70471, 70475.

For k at least eight in a connected graph with no induced k-vertex path, assume the cops on 2 and 4 through k minus one lose to y with contacts 013 on an induced k-cycle. There are adjacent neighbors g and v of y. The contacts of g are 024. The contacts of v are 2 and the last site, with 0 optional. The cops lose against g on 1,3 and 5 through the last site, and against v on 1 and 3 through the penultimate site.
-/

namespace Op606Guard.Roll
set_option maxHeartbeats 26000000
set_option maxRecDepth 16000
def nextTeam : Team 8 := ![1,3,4,5,6]
namespace Shape517
def sub0 : Cert 8 := (.branch 13 6 (.path ![2, 1, 0, 11, 12, 13, 6, 5] 6 true) (.branch 13 4 (.path ![2, 1, 0, 11, 12, 13, 4, 5] 7 false) (.branch 13 7 (.branch 13 10 (.path ![1, 2, 10, 13, 7, 6, 5, 4] 5 true) (.path ![1, 2, 10, 11, 12, 13, 7, 6] 7 true)) (.path ![4, 5, 6, 7, 0, 11, 12, 13] 1 false))))
def sub1 : Cert 8 := (.branch 12 5 (.path ![1, 2, 3, 11, 12, 5, 6, 7] 5 false) (.branch 12 4 (.branch 12 10 (.path ![1, 2, 10, 12, 4, 5, 6, 7] 5 false) (.path ![1, 2, 10, 11, 12, 4, 5, 6] 6 false)) (.branch 12 0 (.path ![6, 5, 4, 3, 2, 1, 0, 12] 0 true) (.branch 12 10 (.path ![3, 4, 5, 6, 7, 0, 10, 12] 2 false) (.next ![1, 2, 11, 5, 0] 3 sub0)))))
def sub2 : Cert 8 := (.branch 11 7 (.path ![1, 2, 10, 11, 7, 6, 5, 4] 5 true) (.branch 11 3 (.branch 11 0 (.next ![1, 2, 3, 6, 7] 3 sub1) (.path ![5, 6, 7, 0, 1, 2, 3, 11] 0 false)) (.path ![7, 6, 5, 4, 3, 2, 10, 11] 1 true)))
def tree : Cert 8 := (.next ![1, 2, 4, 5, 6] 8 sub2)
end Shape517
namespace Shape773
def sub0 : Cert 8 := (.branch 15 6 (.path ![1, 2, 3, 11, 14, 15, 6, 5] 6 true) (.branch 15 7 (.path ![1, 2, 3, 11, 14, 15, 7, 6] 7 true) (.branch 15 4 (.branch 15 10 (.path ![1, 2, 10, 15, 4, 5, 6, 7] 5 false) (.path ![1, 2, 10, 11, 14, 15, 4, 5] 7 false)) (.path ![7, 6, 5, 4, 3, 11, 14, 15] 1 true))))
def sub1 : Cert 8 := (.branch 14 6 (.path ![0, 1, 2, 13, 14, 6, 5, 4] 5 true) (.branch 14 3 (.branch 14 10 (.path ![1, 0, 10, 14, 3, 4, 5, 6] 6 false) (.path ![1, 0, 10, 13, 14, 3, 4, 5] 7 false)) (.branch 14 7 (.path ![14, 7, 0, 1, 2, 3, 4, 5] 7 false) (.branch 14 10 (.path ![3, 4, 5, 6, 7, 0, 10, 14] 2 false) (.branch 14 11 (.next ![1, 2, 11, 3, 5] 8 sub0) (.path ![14, 13, 7, 0, 11, 3, 4, 5] 7 false))))))
def sub2 : Cert 8 := (.branch 13 6 (.path ![1, 0, 11, 12, 13, 6, 5, 4] 5 true) (.branch 13 7 (.branch 13 10 (.branch 13 2 (.branch 13 3 (.path ![1, 0, 10, 13, 3, 4, 5, 6] 6 false) (.next ![1, 2, 0, 4, 5] 8 sub1)) (.path ![1, 2, 10, 13, 7, 6, 5, 4] 5 true)) (.path ![4, 5, 6, 7, 13, 12, 11, 10] 1 false)) (.path ![4, 5, 6, 7, 0, 11, 12, 13] 1 false)))
def sub3 : Cert 8 := (.branch 12 7 (.path ![1, 2, 3, 11, 12, 7, 6, 5] 6 true) (.branch 12 4 (.branch 12 10 (.path ![1, 2, 10, 12, 4, 5, 6, 7] 5 false) (.path ![1, 2, 10, 11, 12, 4, 5, 6] 6 false)) (.branch 12 0 (.path ![6, 5, 4, 3, 2, 1, 0, 12] 0 true) (.branch 12 10 (.path ![3, 4, 5, 6, 7, 0, 10, 12] 2 false) (.next ![0, 1, 11, 4, 5] 4 sub2)))))
def sub4 : Cert 8 := (.branch 11 7 (.path ![1, 2, 10, 11, 7, 6, 5, 4] 5 true) (.branch 11 3 (.branch 11 0 (.next ![1, 2, 3, 5, 6] 8 sub3) (.path ![5, 6, 7, 0, 1, 2, 3, 11] 0 false)) (.path ![7, 6, 5, 4, 3, 2, 10, 11] 1 true)))
def tree : Cert 8 := (.next ![1, 2, 4, 5, 6] 8 sub4)
end Shape773

def attempt (m : Nat) : Cert 8 :=
  if m=517 then Shape517.tree else
  if m=773 then Shape773.tree else
  if m=513 ∨ m=769 then .path ![2,3,4,5,6,7,0,10] 3 false else
  if m=516 ∨ m=772 then .path ![0,7,6,5,4,3,2,10] 2 true else
  if m=644 ∨ m=645 then .path ![1,8,3,4,5,6,7,10] 4 false else
  .path ![1,2,3,4,5,6,7,10] 4 false

theorem checked : ∀ n : Fin 1024, let m:=n.val
    m.testBit 9=true → (∀ j, m.testBit (nextTeam j)=false) →
    (∃ i : Fin 8, m.testBit i.val=true) →
    m=900 ∨ m=901 ∨ check 5 (attempt m) (mark Switch.sg 10 m) 11 nextTeam 10=true := by decide +kernel
end Op606Guard.Roll

namespace Op606Guard.Roll
open Op606Rotation
set_option maxHeartbeats 3800000
variable {V : Type*} {G : SimpleGraph V} {k t : Nat}

def group (hk : 8 ≤ k) (f : SimpleGraph.cycleGraph k ↪g G) (i : Fin (k-3)) : V :=
  if i.val=0 then f ⟨1,by omega⟩ else f ⟨i.val+2,by have:=i.isLt;omega⟩

theorem transfer [NeZero k] (hc : G.Connected) (hk : 8≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (y g : V) (yg : G.Adj y g)
    (Y : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (Gg : ∀ i, G.Adj g (f i) ↔ i.val=0 ∨ i.val=2 ∨ i.val=4)
    (ly : ¬CopsCanWinFrom G (k-3) (Paired.first hk f) y)
    (v : V) (gv : G.Adj g v) (no : ∀ i, ¬G.Adj v (f i)) :
    CopsCanWinFrom G (k-3) (group hk f) v := by
  have off (i : Fin k) : v≠f i ∧ ¬G.Adj v (f i) := by
    refine ⟨?_,no i⟩
    intro e
    let j : Fin k := ⟨if i.val=0 then 1 else i.val-1,by have:=i.isLt;split <;> omega⟩
    apply no j
    rw [e,f.map_rel_iff,Op606Long.cycle_adjacency (by omega)]
    dsimp [j,Op606Long.cyclic];split <;> omega
  obtain ⟨R,vr,conn,far,boundary⟩:=region f v off
  let a : Fin k:=⟨1,by omega⟩
  let D : Fin (k-3) → V:=fun i => if i.val=0 then f ⟨0,by omega⟩ else block f i
  have cover (i) : ∃ j, D j=block (turn f a) i := by
    have hi:=i.isLt
    refine ⟨⟨if i.val+4=k then 0 else i.val+1,by split <;> omega⟩,?_⟩
    unfold D block
    change _=f (⟨i.val+3,by omega⟩+a)
    split_ifs <;> apply congrArg f <;> apply Fin.ext <;> rw [Fin.val_add] <;> dsimp [a]
    all_goals try rw [Nat.mod_eq_of_lt (by omega)]
    all_goals try rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    all_goals first | contradiction | omega
  have inj : Function.Injective (block (turn f a)) := by
    intro i j e
    unfold block at e
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val ((turn f a).injective e)))
  refine .step _ v D ?_ ?_
  · intro i
    right
    unfold D group block
    split_ifs <;> rw [f.map_rel_iff,Op606Long.cycle_adjacency (by omega)] <;> dsimp [Op606Long.cyclic] <;> omega
  intro z mv
  apply rearrange inj cover
  by_cases hz : z∈R
  · refine .step _ _ (block f) ?_ ?_
    · intro i
      right
      let u : Fin k:=⟨i.val+3,by have:=i.isLt;omega⟩
      change G.Adj (f (u+a)) (f u)
      rw [f.map_rel_iff,Op606Long.cycle_adjacency (by omega), Fin.val_add]
      dsimp [a,Op606Long.cyclic]
      have:=u.isLt
      by_cases lo : u.val+1<k
      · rw [Nat.mod_eq_of_lt lo];omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
    intro w wm
    by_cases hw : w∈R
    · exact pk_free_middle_hole_near_loss_blocks_alternating_exit G hc hk hp f y g yg Y Gg ly
        R conn far boundary ⟨v,vr,gv⟩ w hw
    have e:=wm.resolve_left (fun eq => hw (eq ▸ hz))
    obtain ⟨i,q⟩:=boundary_cover (by omega) hp f (far _ hz) e (boundary _ hw ⟨z,hz,e⟩)
    exact covered_win ⟨i,.inr q⟩
  have e:=mv.resolve_left (fun eq => hz (eq ▸ vr))
  obtain ⟨j,hj⟩:=boundary _ hz ⟨v,vr,e⟩
  have hit : ∃ i, G.Adj z (turn f a i):=
    ⟨j-a,by change G.Adj z (f (j-a+a));rwa [sub_add_cancel]⟩
  obtain ⟨i,q⟩:=boundary_cover (by omega) hp (turn f a) (fun i => off (i+a)) e hit
  exact covered_win ⟨i,.inr q⟩

theorem advance [NeZero (8+t)] (hc : G.Connected) (hk : 8≤8+t) (hp : IsPkFree G (8+t))
    (f : SimpleGraph.cycleGraph (8+t) ↪g G) (y g : V) (yg : G.Adj y g)
    (Y : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (Gg : ∀ i, G.Adj g (f i) ↔ i.val=0 ∨ i.val=2 ∨ i.val=4)
    (ly : ¬CopsCanWinFrom G (8+t-3) (Paired.first hk f) y)
    (lg : ¬CopsCanWinFrom G (8+t-3) (Paired.counter hk f) g) :
    ∃ v, G.Adj g v ∧ G.Adj y v ∧ (∀ i, G.Adj v (f i) ↔
        i.val=2 ∨ i.val+1=8+t ∨ (i.val=0 ∧ G.Adj v (f ⟨0,by omega⟩))) ∧
       ¬CopsCanWinFrom G (8+t-3) (group hk f) v := by
  obtain ⟨v,gv,l⟩:=Paired.evade (D:=group hk f) lg (by
    intro i
    unfold group Paired.counter block
    split_ifs <;> try exact .inl rfl
    · left;apply congrArg f;apply Fin.ext;dsimp;omega
    · right;rw [f.map_rel_iff,Op606Long.cycle_adjacency (by omega)];dsimp [Op606Long.cyclic];omega)
    ⟨⟨2,by omega⟩,(Gg ⟨4,by omega⟩).mpr (.inr (.inr rfl))⟩
  have find (i : Fin (8+t)) (p : i.val=1 ∨ 3≤ i.val ∧ i.val+1<8+t) :
      ∃ j, group hk f j=f i := by
    refine ⟨⟨i.val-2,by omega⟩,?_⟩
    unfold group
    split_ifs <;> apply congrArg f <;> apply Fin.ext <;> dsimp at * <;> omega
  have avoid (i : Fin (8+t)) (p : i.val=1 ∨ 3≤ i.val ∧ i.val+1<8+t) : ¬G.Adj v (f i) := by
    obtain ⟨j,r⟩:=find i p
    rw [←r];exact fun e => l (covered_win ⟨j,.inr e.symm⟩)
  let x:=Function.update (sites 5 f (by decide)) 8 y
  have a:=start 5 f (by decide) (by decide)
  have A : View 5 f x 9 Switch.sy := by
    apply a.marked 11
    · intro j e;have:=(Y _).mp e;dsimp [fill] at this;omega
    intro i
    have bit : ∀ j : Fin 8, (11:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=1 ∨ j.val=3:=by decide
    rw [bit,a.base _ i.isLt,Y];dsimp [place];split <;>omega
  let X:=Function.update x 9 g
  have xy : x 8=y:=Function.update_self ..
  have B : View 5 f X 10 Switch.sg := by
    apply A.marked 277
    · intro j e;have:=(Gg _).mp e;dsimp [fill] at this;omega
    intro i
    have hi:=i.isLt
    have bit : ∀ j : Fin 9, (277:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=2 ∨ j.val=4 ∨ j.val=8:=by decide
    rw [bit]
    by_cases lo : i.val<8
    · rw [A.base _ lo,Gg];dsimp [place];split <;>omega
    rw [show i.val=8 by omega,xy];simp [yg.symm]
  have X8 : X 8=y:=by unfold X;rw [Function.update_of_ne (by decide : (8:Nat)≠9),xy]
  have X9 : X 9=g:=Function.update_self ..
  have tail (j) : ¬G.Adj v (fill f 5 B.cut j) := by
    unfold fill;apply avoid;have:=j.isLt;dsimp;omega
  obtain ⟨m,lt,bits⟩:=encode 10 (fun i => G.Adj v (X i))
  have desc := Switch.contact B v m tail bits
  have clear (i) : m.testBit (nextTeam i)=false := by
    have sm:=(show ∀ i, nextTeam i<8 by decide) i
    have a':=(show ∀ i, nextTeam i=1 ∨ 3≤nextTeam i ∧ nextTeam i<7 by decide) i
    apply Bool.eq_false_iff.mpr
    intro u
    have e:=(bits _ (by omega : nextTeam i<10)).mpr u
    rw [B.base _ sm] at e
    exact avoid _ (by dsimp [place];split <;>omega) e
  have touch : ∃ j : Fin 8, m.testBit j.val=true := by
    by_contra no
    apply l
    refine transfer hc hk hp f y g yg Y Gg ly v gv ?_
    intro i e
    obtain ⟨j,_,r⟩:=(desc i).mp e;exact no ⟨j,r⟩
  have upper : m.testBit 9=true:=(bits _ (by decide : 9<10)).mp (by rw [X9];exact gv.symm)
  have shape : m=900 ∨ m=901 := by
    rcases checked ⟨m,lt⟩ upper clear touch with e|e|ok
    · exact .inl e
    · exact .inr e
    exfalso
    have h:=B.marked m tail (fun i => bits _ i.isLt)
    have sm : ∀ i, nextTeam i<8:=by decide
    have inj : Function.Injective nextTeam:=fun i j => (show ∀ i j, nextTeam i=nextTeam j → i=j by decide) i j
    apply l
    refine rearrange (h.injective nextTeam sm inj) ?_ ?_
    · intro i
      rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
      · rw [named,h.base _ (sm j)];apply find
        have:=(show ∀ i, nextTeam i=1 ∨ 3≤nextTeam i ∧ nextTeam i<7 by decide) j
        dsimp [place];split <;>omega
      · rw [guard];unfold fill;apply find;have:=j.isLt;dsimp;omega
    · by_contra loss
      apply sound (attempt m) hp h _ ok
      unfold Loss;rw [Function.update_self];exact loss
  have yv : G.Adj y v := by
    rw [G.adj_comm,←X8,bits 8 (by decide)]
    rcases shape with rfl|rfl <;> decide
  refine ⟨v,gv,yv,?_,l⟩
  have mz : ∀ j : Fin 8, m.testBit j.val=true ↔ j.val=2 ∨ j.val=7 ∨ (j.val=0 ∧ m=901) := by
    rcases shape with rfl|rfl <;> decide
  intro i
  constructor
  · intro e
    obtain ⟨j,rfl,p⟩:=(desc i).mp e
    have a':=(mz _).mp p
    have b : (place t 5 j).val=2 ∨ (place t 5 j).val+1=8+t ∨ (place t 5 j).val=0 := by
      dsimp [place];split <;> omega
    rcases b with b|b|b
    · exact .inl b
    · exact .inr (.inl b)
    · exact .inr (.inr ⟨b,by rwa [←show place t 5 j=⟨0,by omega⟩ from Fin.ext b]⟩)
  · rintro (e|e|⟨e,h'⟩)
    · exact (desc i).mpr ⟨⟨2,by decide⟩,by apply Fin.ext;dsimp [place];omega,(mz _).mpr (.inl rfl)⟩
    · exact (desc i).mpr ⟨⟨7,by decide⟩,by apply Fin.ext;dsimp [place];omega,(mz _).mpr (.inr (.inl rfl))⟩
    · rwa [show i=⟨0,by omega⟩ from Fin.ext e]
end Op606Guard.Roll

theorem pk_free_middle_hole_near_loss_forces_rotated_endpoints {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} (hk : 8≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (y : V)
    (Y : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (ly : ¬CopsCanWinFrom G (k-3) (fun i => if i.val=0 then f ⟨2,by omega⟩
      else Op606Rotation.block f i) y) :
    ∃ g v, G.Adj y g ∧ G.Adj g v ∧ G.Adj y v ∧
      (∀ i, G.Adj g (f i) ↔ i.val=0 ∨ i.val=2 ∨ i.val=4) ∧
      (∀ i, G.Adj v (f i) ↔ i.val=2 ∨ i.val+1=k ∨ (i.val=0 ∧ G.Adj v (f ⟨0,by omega⟩))) ∧
      ¬CopsCanWinFrom G (k-3) (fun i => if i.val=0 then f ⟨1,by omega⟩
        else if i.val=1 then f ⟨3,by omega⟩ else Op606Rotation.block f i) g ∧
      ¬CopsCanWinFrom G (k-3) (fun i => if i.val=0 then f ⟨1,by omega⟩
        else f ⟨i.val+2,by have:=i.isLt;omega⟩) v := by
  obtain ⟨t,rfl⟩ : ∃ t, k=8+t := ⟨k-8,by omega⟩
  letI : NeZero (8+t):=⟨by omega⟩
  obtain ⟨g,yg,Gg,lg⟩:=(pk_free_middle_hole_loss_requires_both_alternating_triples G hc hk hp f y Y ly).2
  obtain ⟨v,gv,yv,Vv,lv⟩:=Op606Guard.Roll.advance hc hk hp f y g yg Y Gg ly lg
  exact ⟨g,v,yg,gv,yv,Gg,Vv,lg,lv⟩
