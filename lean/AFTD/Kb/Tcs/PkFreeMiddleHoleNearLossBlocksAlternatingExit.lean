import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedFarRegionOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleFourSiteGateComplete
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeMiddleHoleLossRequiresBothAlternatingTriples
import AFTD.Kb.Tcs.PkFreeHoleFarRegionOfNearFiveSiteExit
import AFTD.Kb.Tcs.PkFreeHoleMaximumGapGuardHandoff
import AFTD.Kb.Tcs.PkFreeHoleDominatedRegionLossExitOnAnyFourSites
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Bit

/-!
# pk_free_middle_hole_near_loss_blocks_alternating_exit

Topic: graphs   Node: e8318f3381cc

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Continuations of the middle-hole argument using the guarded-subdivision checker. Experiments 70441, 70444, 70448.

Suppose G is connected with no induced path on k vertices for k at least eight. Take an induced k-cycle, and adjacent vertices y and g with exact cycle contacts 0,1,3 and 0,2,4 respectively. Suppose the cops on 2 and 4 through k minus one lose against y. Then the usual consecutive block of k minus three cops wins against any robber in a connected far region with an exit at g. Here the region misses the cycle and its neighbors and every neighbor outside the region touches the cycle.
-/

namespace Op606Guard.Switch
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def sy := mark (initial 8) 8 11
def sg := mark sy 9 277
def su := mark sg 10 512
def sv := mark su 11 1024
def sh := mark sv 12 1326

def out1 : Team 8 := ![9,4,6,7,0]
def out2 : Team 8 := ![12,4,5,6,7]

def rule1 (m : Nat) : Cert 8 :=
  if m=3374 then .path ![11, 12, 3, 4, 9, 0, 7, 6] 7 true else
  if m=3372 then .path ![11, 12, 3, 4, 9, 0, 7, 6] 7 true else
  if m=3370 then .path ![2, 9, 0, 7, 6, 5, 12, 11] 4 true else
  if m=3368 then .path ![1, 2, 9, 10, 12, 5, 6, 7] 5 false else
  if m=3362 then .path ![2, 9, 0, 7, 6, 5, 12, 11] 4 true else
  if m=3360 then .path ![1, 2, 9, 10, 12, 5, 6, 7] 5 false else
  if m=3342 then .path ![0, 7, 6, 5, 4, 3, 12, 10] 2 true else
  if m=3340 then .path ![0, 7, 6, 5, 4, 3, 12, 10] 2 true else
  if m=3338 then .path ![0, 7, 6, 5, 4, 3, 12, 10] 2 true else
  if m=3336 then .path ![0, 7, 6, 5, 4, 3, 12, 10] 2 true else
  if m=3334 then .path ![0, 7, 6, 5, 4, 3, 2, 12] 2 true else
  if m=3332 then .path ![0, 7, 6, 5, 4, 3, 2, 12] 2 true else
  if m=3330 then .path ![1, 12, 10, 9, 4, 5, 6, 7] 5 false else
  if m=2350 then .path ![3, 12, 5, 6, 7, 0, 9, 10] 2 false else
  if m=2348 then .path ![1, 0, 7, 6, 5, 12, 11, 10] 3 true else
  if m=2346 then .path ![2, 9, 0, 7, 6, 5, 12, 11] 4 true else
  if m=2344 then .path ![1, 0, 7, 6, 5, 12, 11, 10] 3 true else
  if m=2340 then .path ![1, 0, 7, 6, 5, 12, 11, 10] 3 true else
  if m=2338 then .path ![2, 9, 0, 7, 6, 5, 12, 11] 4 true else
  if m=2336 then .path ![1, 0, 7, 6, 5, 12, 11, 10] 3 true else
  if m=2318 then .path ![0, 7, 6, 5, 4, 3, 12, 11] 2 true else
  if m=2316 then .path ![0, 7, 6, 5, 4, 3, 12, 11] 2 true else
  if m=2314 then .path ![0, 7, 6, 5, 4, 3, 12, 11] 2 true else
  if m=2312 then .path ![0, 7, 6, 5, 4, 3, 12, 11] 2 true else
  if m=2310 then .path ![0, 7, 6, 5, 4, 3, 2, 12] 2 true else
  if m=2308 then .path ![0, 7, 6, 5, 4, 3, 2, 12] 2 true else
  if m=2306 then .path ![1, 12, 11, 10, 9, 4, 5, 6] 6 false else
  if m=1324 then .path ![1, 0, 7, 6, 5, 12, 10, 11] 3 true else
  if m=1320 then .path ![1, 0, 7, 6, 5, 12, 10, 11] 3 true else
  if m=1316 then .path ![1, 0, 7, 6, 5, 12, 10, 11] 3 true else
  if m=1314 then .path ![3, 2, 9, 0, 7, 6, 5, 12] 5 true else
  if m=1312 then .path ![1, 0, 7, 6, 5, 12, 10, 11] 3 true else
  if m=1294 then .path ![0, 7, 6, 5, 4, 3, 12, 10] 2 true else
  if m=1292 then .path ![0, 7, 6, 5, 4, 3, 12, 10] 2 true else
  if m=1290 then .path ![0, 7, 6, 5, 4, 3, 12, 10] 2 true else
  if m=1288 then .path ![0, 7, 6, 5, 4, 3, 12, 10] 2 true else
  if m=1286 then .path ![0, 7, 6, 5, 4, 3, 2, 12] 2 true else
  if m=1284 then .path ![0, 7, 6, 5, 4, 3, 2, 12] 2 true else
  if m=1282 then .path ![1, 12, 10, 9, 4, 5, 6, 7] 5 false else
  if m=302 then .path ![3, 12, 5, 6, 7, 0, 9, 10] 2 false else
  if m=300 then .path ![3, 12, 5, 6, 7, 0, 9, 10] 2 false else
  if m=298 then .path ![3, 12, 5, 6, 7, 0, 9, 10] 2 false else
  if m=296 then .path ![3, 12, 5, 6, 7, 0, 9, 10] 2 false else
  if m=294 then .path ![6, 5, 12, 1, 0, 9, 10, 11] 0 true else
  if m=292 then .path ![7, 6, 5, 12, 2, 9, 10, 11] 1 true else
  if m=290 then .path ![3, 2, 9, 0, 7, 6, 5, 12] 5 true else
  if m=288 then .path ![3, 2, 1, 0, 7, 6, 5, 12] 5 true else
  if m=270 then .path ![2, 12, 8, 0, 7, 6, 5, 4] 5 true else
  if m=268 then .path ![1, 0, 7, 6, 5, 4, 3, 12] 3 true else
  if m=266 then .path ![5, 6, 7, 0, 9, 2, 3, 12] 0 false else
  if m=264 then .path ![1, 0, 7, 6, 5, 4, 3, 12] 3 true else
  if m=262 then .path ![0, 7, 6, 5, 4, 3, 2, 12] 2 true else
  if m=260 then .path ![0, 7, 6, 5, 4, 3, 2, 12] 2 true else
  if m=258 then .path ![3, 4, 5, 6, 7, 0, 1, 12] 2 false else
  .path ![0,1,2,3,4,5,6,7] 5 false

theorem check1 : ∀ n : Fin 4096, let m:=n.val
    m.testBit 8=true → (∀ j, m.testBit (out1 j)=false) →
    (∃ i : Fin 8, m.testBit i.val=true) →
    m=1322 ∨ m=1326 ∨ m=1318 ∨ m=2342 ∨ m=3366 ∨ m=3364 ∨
     check 5 (rule1 m) (mark sv 12 m) 13 out1 12=true := by decide +kernel

def rule2 (m : Nat) : Cert 8 :=
  if m=783 then .path ![11, 10, 12, 2, 13, 0, 7, 6] 7 true else
  if m=782 then .path ![2, 13, 8, 0, 7, 6, 5, 4] 5 true else
  if m=781 then .path ![11, 10, 12, 2, 13, 0, 7, 6] 7 true else
  if m=780 then .path ![1, 0, 7, 6, 5, 4, 3, 13] 3 true else
  if m=779 then .path ![11, 10, 12, 3, 13, 0, 7, 6] 7 true else
  if m=777 then .path ![11, 10, 12, 3, 13, 0, 7, 6] 7 true else
  if m=776 then .path ![1, 0, 7, 6, 5, 4, 3, 13] 3 true else
  if m=775 then .path ![11, 10, 12, 2, 13, 0, 7, 6] 7 true else
  if m=774 then .path ![0, 7, 6, 5, 4, 3, 2, 13] 2 true else
  if m=773 then .path ![11, 10, 12, 2, 13, 0, 7, 6] 7 true else
  if m=772 then .path ![0, 7, 6, 5, 4, 3, 2, 13] 2 true else
  if m=771 then .path ![2, 3, 4, 5, 6, 7, 0, 13] 3 false else
  if m=770 then .path ![3, 4, 5, 6, 7, 0, 1, 13] 2 false else
  if m=769 then .path ![2, 3, 4, 5, 6, 7, 0, 13] 3 false else
  if m=271 then .path ![11, 10, 12, 2, 13, 0, 7, 6] 7 true else
  if m=270 then .path ![2, 13, 8, 0, 7, 6, 5, 4] 5 true else
  if m=269 then .path ![11, 10, 12, 2, 13, 0, 7, 6] 7 true else
  if m=268 then .path ![1, 0, 7, 6, 5, 4, 3, 13] 3 true else
  if m=267 then .path ![11, 10, 12, 3, 13, 0, 7, 6] 7 true else
  if m=266 then .path ![5, 6, 7, 0, 9, 2, 3, 13] 0 false else
  if m=265 then .path ![11, 10, 12, 3, 13, 0, 7, 6] 7 true else
  if m=264 then .path ![1, 0, 7, 6, 5, 4, 3, 13] 3 true else
  if m=263 then .path ![11, 10, 12, 2, 13, 0, 7, 6] 7 true else
  if m=262 then .path ![0, 7, 6, 5, 4, 3, 2, 13] 2 true else
  if m=261 then .path ![11, 10, 12, 2, 13, 0, 7, 6] 7 true else
  if m=260 then .path ![0, 7, 6, 5, 4, 3, 2, 13] 2 true else
  if m=259 then .path ![2, 3, 4, 5, 6, 7, 0, 13] 3 false else
  if m=258 then .path ![3, 4, 5, 6, 7, 0, 1, 13] 2 false else
  if m=257 then .path ![2, 3, 4, 5, 6, 7, 0, 13] 3 false else
  .path ![0,1,2,3,4,5,6,7] 5 false

theorem check2 : ∀ n : Fin 1024, let m:=n.val
    m.testBit 8=true → (∀ i : Fin 8, 4 ≤ i.val → m.testBit i.val=false) →
    (∃ i : Fin 8, m.testBit i.val=true) →
    m=778 ∨ check 5 (rule2 m) (mark sh 13 m) 14 out2 13=true := by decide +kernel
def sub0 : Cert 8 := (.branch 18 6 (.path ![3, 2, 1, 14, 17, 18, 6, 5] 6 true) (.branch 18 7 (.path ![3, 2, 1, 14, 17, 18, 7, 6] 7 true) (.branch 18 0 (.branch 18 13 (.path ![5, 6, 7, 0, 18, 13, 3, 2] 0 false) (.path ![3, 13, 14, 17, 18, 0, 7, 6] 7 true)) (.path ![5, 6, 7, 0, 1, 14, 17, 18] 0 false))))
def sub1 : Cert 8 := (.branch 17 6 (.path ![2, 1, 0, 16, 17, 6, 5, 4] 5 true) (.branch 17 14 (.branch 17 7 (.branch 17 13 (.path ![2, 1, 13, 17, 7, 6, 5, 4] 5 true) (.path ![2, 1, 13, 16, 17, 7, 6, 5] 6 true)) (.branch 17 3 (.path ![5, 6, 7, 0, 1, 2, 3, 17] 0 false) (.branch 17 13 (.path ![4, 5, 6, 7, 0, 1, 13, 17] 1 false) (.next ![1, 2, 14, 3, 5] 8 sub0)))) (.path ![6, 5, 4, 14, 1, 0, 16, 17] 0 true)))
def sub2 : Cert 8 := (.branch 16 7 (.path ![2, 1, 14, 15, 16, 7, 6, 5] 6 true) (.branch 16 0 (.branch 16 13 (.branch 16 4 (.path ![2, 1, 13, 16, 4, 5, 6, 7] 5 false) (.next ![0, 2, 1, 4, 5] 4 sub1)) (.path ![5, 6, 7, 0, 16, 15, 14, 13] 0 false)) (.path ![5, 6, 7, 0, 1, 14, 15, 16] 0 false)))
def sub3 : Cert 8 := (.branch 15 0 (.path ![2, 3, 4, 14, 15, 0, 7, 6] 7 true) (.branch 15 5 (.branch 15 13 (.path ![0, 7, 6, 5, 15, 13, 3, 2] 2 true) (.path ![0, 7, 6, 5, 15, 14, 13, 3] 2 true)) (.branch 15 1 (.path ![3, 4, 5, 6, 7, 0, 1, 15] 2 false) (.branch 15 13 (.path ![4, 5, 6, 7, 0, 1, 13, 15] 1 false) (.next ![1, 2, 14, 5, 6] 3 sub2)))))
def sub4 : Cert 8 := (.branch 14 0 (.path ![5, 6, 7, 0, 14, 13, 3, 2] 0 false) (.branch 14 4 (.branch 14 1 (.next ![2, 3, 4, 6, 7] 8 sub3) (.path ![14, 4, 3, 2, 1, 0, 7, 6] 7 true)) (.path ![0, 7, 6, 5, 4, 3, 13, 14] 2 true)))
def tree : Cert 8 := (.next ![2, 3, 5, 6, 7] 8 sub4)

theorem check3 : check 5 tree (mark sh 13 778) 14 out2 13=true := by decide +kernel
end Op606Guard.Switch

namespace Op606Guard.Switch
open Op606Rotation
set_option maxHeartbeats 4400000
variable {V : Type*} {G : SimpleGraph V} {k : Nat}

def swap (f : SimpleGraph.cycleGraph k ↪g G) (g h : V) (i : Fin k) :=
  if i.val=1 then g else if i.val=4 then h else f i

def replace (hk : 8≤k) (f : SimpleGraph.cycleGraph k ↪g G)
    (g h u : V) (far : ∀ i, ¬G.Adj u (f i)) (gu : G.Adj g u) (hu : G.Adj h u)
    (gh : ¬G.Adj g h)
    (Gg : ∀ i, G.Adj g (f i) ↔ i.val=0 ∨ i.val=2 ∨ i.val=4)
    (Hh : ∀ i, G.Adj h (f i) ↔ i.val=1 ∨ i.val=3 ∨ i.val=5) :
    SimpleGraph.cycleGraph k ↪g G where
  toFun:=swap f g h
  inj' := by
    have ng (i) : g≠f i:=fun e => far i (e ▸ gu.symm)
    have nh (i) : h≠f i:=fun e => far i (e ▸ hu.symm)
    have diff : g≠h := by
      intro e
      have a:= (Gg ⟨0,by omega⟩).mpr (.inl rfl)
      rw [e,Hh] at a
      simp at a
    intro i j eq
    unfold swap at eq
    split_ifs at eq <;> first | exact f.injective eq | exact (diff eq).elim | exact (diff eq.symm).elim | exact (ng _ eq).elim | exact (ng _ eq.symm).elim | exact (nh _ eq).elim | exact (nh _ eq.symm).elim | apply Fin.ext; omega
  map_rel_iff' := by
    intro i j
    change G.Adj (swap f g h i) (swap f g h j) ↔ (SimpleGraph.cycleGraph k).Adj i j
    unfold swap
    have hg : ¬G.Adj h g:=fun e => gh e.symm
    have rev (a : V) (i) : G.Adj (f i) a ↔ G.Adj a (f i):=G.adj_comm ..
    split_ifs <;> first | exact f.map_rel_iff | skip
    all_goals
      simp only [Op606Long.cycle_adjacency (by omega : 3≤k),Op606Long.cyclic,
        SimpleGraph.irrefl,rev,Gg,Hh,gh,hg]
      first | omega | simp_all

theorem conclude (hc : G.Connected) [NeZero k] (hk : 8≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (g h u v : V)
    (far : ∀ i, ¬G.Adj u (f i)) (off : ∀ i, v≠f i ∧ ¬G.Adj v (f i))
    (gu : G.Adj g u) (hu : G.Adj h u) (gh : ¬G.Adj g h)
    (uv : G.Adj u v) (gv : ¬G.Adj g v) (hv : ¬G.Adj h v)
    (Gg : ∀ i, G.Adj g (f i) ↔ i.val=0 ∨ i.val=2 ∨ i.val=4)
    (Hh : ∀ i, G.Adj h (f i) ↔ i.val=1 ∨ i.val=3 ∨ i.val=5)
    (C : Fin (k-3) → V)
    (cover : ∀ i : Fin k, i.val<2 ∨ 5≤ i.val → ∃ j, C j=swap f g h i) :
    CopsCanWinFrom G (k-3) C v := by
  let F:=replace hk f g h u far gu hu gh Gg Hh
  have vg : v≠g := by
    intro e; apply (off ⟨0,by omega⟩).2;rw [e];exact (Gg _).mpr (.inl rfl)
  have vh : v≠h := by
    intro e; apply (off ⟨1,by omega⟩).2;rw [e];exact (Hh _).mpr (.inl rfl)
  have miss (i) : v≠F i ∧ ¬G.Adj v (F i) := by
    change v≠swap f g h i ∧ ¬G.Adj v (swap f g h i)
    unfold swap;split_ifs
    · exact ⟨vg,fun e => gv e.symm⟩
    · exact ⟨vh,fun e => hv e.symm⟩
    · exact off i
  have shape (i) : G.Adj u (F i) ↔ i.val=1 ∨ i.val=4 := by
    change G.Adj u (swap f g h i) ↔ _
    unfold swap
    split_ifs <;> simp [gu.symm,hu.symm,far] <;> omega
  obtain ⟨S,vs,conn,away,boundary⟩:=region F v miss
  let a : Fin k:=⟨1,by omega⟩
  let b : Fin k:=⟨2,by omega⟩
  have out : u∉S := fun e => (away _ e a).2 ((shape _).mpr (.inl rfl))
  have full:=pk_free_hole_four_site_gate_complete G (by omega) hp (turn F a) S conn
    (fun x X i => away _ X (i+a)) u (fun i e => (miss (i+a)).2 (e ▸ uv.symm))
    ⟨0,by change G.Adj u (F (0+a));rw [zero_add];exact (shape a).mpr (.inl rfl)⟩ (by
      intro i e
      have q:=(shape (i+a)).mp e
      rw [Fin.val_add] at q
      dsimp [a] at q
      have:=i.isLt
      by_cases l : i.val+1<k
      · rw [Nat.mod_eq_of_lt l] at q;omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at q;omega) ⟨v,vs,uv⟩
  have inj : Function.Injective (block (turn F b)) := by
    intro i j e
    unfold block at e
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val ((turn F b).injective e)))
  refine rearrange inj ?_ ?_
  · intro i
    let j : Fin k:=⟨i.val+3,by have:=i.isLt;omega⟩+b
    apply cover j
    have:=i.isLt
    unfold j b;rw [Fin.val_add];dsimp
    by_cases l : i.val+3+2<k
    · rw [Nat.mod_eq_of_lt l];omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  · refine pk_free_hole_dominated_far_region_of_length_at_least_eight G hc hk hp (turn F b) S conn
      (fun x X i => away _ X (i+b)) ?_ ⟨u,fun z hz => .inr (full z hz)⟩ v vs
    intro q nq hit
    obtain ⟨j,hj⟩:=boundary q nq hit
    exact ⟨j-b,by change G.Adj q (F (j-b+b));rwa [sub_add_cancel]⟩
end Op606Guard.Switch

namespace Op606Guard.Switch
open Op606Rotation
open Op606Tableau (Mem)
set_option maxHeartbeats 3200000
variable {V : Type*} {G : SimpleGraph V} {t n : Nat} {x : Nat → V}
  {f : SimpleGraph.cycleGraph (8+t) ↪g G} {m : Mem}

theorem locate (i : Fin (8+t)) : (∃ j : Fin 8, place t 5 j=i) ∨
    ∃ j : Fin t, i.val=6+j.val := by
  have hi:=i.isLt
  by_cases lo : i.val ≤ 5
  · left;exact ⟨⟨i.val,by omega⟩,by apply Fin.ext;dsimp [place];split <;> omega⟩
  by_cases high : 6+t ≤ i.val
  · left;exact ⟨⟨i.val-t,by omega⟩,by apply Fin.ext;dsimp [place];split <;> omega⟩
  exact .inr ⟨⟨i.val-6,by omega⟩,by dsimp;omega⟩

def initTeam : Team 8 := ![2,4,5,6,7]

theorem firstLoss (h : View 5 f x n m) (y : V) (xy : x 8=y)
    (lose : ¬ CopsCanWinFrom G (8+t-3) (Paired.first (by omega) f) y) :
    Loss 5 f h.cut x initTeam 8 := by
  intro win
  apply lose
  have small : ∀ i, initTeam i<8:=by decide
  have inj : Function.Injective initTeam:=
    fun i j => (show ∀ i j, initTeam i=initTeam j → i=j by decide) i j
  rw [←xy]
  refine rearrange (h.injective initTeam small inj) ?_ win
  have find (u : Fin (8+t)) (hu : u.val=2 ∨ 4≤u.val) :
      ∃ j, Paired.first (by omega) f j=f u := by
    refine ⟨⟨u.val-3,by have:=u.isLt;omega⟩,?_⟩
    unfold Paired.first block
    split_ifs <;> apply congrArg f <;> apply Fin.ext <;> dsimp at * <;> omega
  intro i
  rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [named,h.base _ (small j)]
    apply find
    have:=(show ∀ a, initTeam a=2 ∨ 4≤ initTeam a by decide) j
    dsimp [place];split <;> omega
  · rw [guard];unfold fill;apply find;dsimp;omega

theorem contact (h : View 5 f x n m) (z : V) (mask : Nat)
    (tail : ∀ j, ¬G.Adj z (fill f 5 h.cut j))
    (bits : ∀ i, i<n → (G.Adj z (x i) ↔ mask.testBit i=true)) (i : Fin (8+t)) :
    G.Adj z (f i) ↔ ∃ j : Fin 8, place t 5 j=i ∧ mask.testBit j.val=true := by
  have back (j : Fin 8) : G.Adj z (f (place t 5 j)) ↔ mask.testBit j.val=true := by
    rw [←h.base _ j.isLt];exact bits _ (by have:=j.isLt;have:=h.large;omega)
  constructor
  · intro e
    rcases locate i with ⟨j,rfl⟩|⟨j,r⟩
    · exact ⟨j,rfl,(back _).mp e⟩
    have pos : fill f 5 h.cut j=f i:=by unfold fill;congr 1;exact Fin.ext r.symm
    exact (tail j (pos.symm ▸ e)).elim
  · rintro ⟨j,rfl,r⟩;exact (back j).mpr r

theorem fire [NeZero (8+t)] (hc : G.Connected) (hp : IsPkFree G (8+t))
    (h : View 5 f x n m) (hn : 8<n)
    (profile : ∀ i, G.Adj (x 8) (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (lose : Loss 5 f h.cut x initTeam 8)
    (q : Team 8) (a : Nat) (bd : ∀ i, q i<n)
    (ok : legal 8 5 m initTeam q a) (touch : hit 8 5 m q 8)
    (back : Team 8) (moves : ∀ i, direct 8 5 m (q i) (back i))
    (d : Nat) (hd : d≤1)
    (sites : ∀ j : Fin 8, j.val<d ∨ d+3≤j.val → ∃ i, back i=j.val) :
    ∃ z mask, mask<2^n ∧ (∀ i, i<n → (G.Adj z (x i) ↔ mask.testBit i=true)) ∧
      (∀ j, ¬G.Adj z (fill f 5 h.cut j)) ∧ (∃ i : Fin 8, mask.testBit i.val=true) ∧
      mask.testBit 8=true ∧ (∀ i, mask.testBit (q i)=false) ∧
      View 5 f (Function.update x n z) (n+1) (mark m n mask) ∧
      Loss 5 f h.cut (Function.update x n z) q n := by
  obtain ⟨z,hz,l⟩:=h.advance lose q a hn bd ok touch
  let X:=Function.update x n z
  let F:=fill f 5 h.cut
  let C:=roster x F q
  let D:=roster x F back
  have eq : roster X F q=C := by
    funext i
    unfold C X
    rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [named,named,Function.update_of_ne (ne_of_lt (bd j))]
    · rw [guard,guard]
  have lost : ¬CopsCanWinFrom G (8+t-3) C z := by
    change ¬CopsCanWinFrom G (8+t-3) (roster X F q) (X n) at l
    rw [eq,show X n=z from Function.update_self ..] at l
    exact l
  have tail (j) : ¬G.Adj z (F j) := by
    have e:=hz.clearTail n (by omega) (by omega) j
    rw [Function.update_self] at e
    exact e
  have yz : G.Adj (x 8) z := by
    have e:=(hz.graph 8 n true (by unfold after;rw [if_pos (.inr ⟨rfl,rfl⟩)])).2.2.mpr
      ⟨rfl,.inr (by dsimp [seam,endSite];omega)⟩
    rwa [Function.update_self,Function.update_of_ne (ne_of_lt hn)] at e
  obtain ⟨mask,sm,bits⟩:=encode n (fun i => G.Adj z (x i))
  have clear (i) : mask.testBit (q i)=false := by
    apply Bool.eq_false_iff.mpr
    intro e
    have adj:=(bits _ (bd i)).mpr e
    rw [←named x F q i] at adj
    exact lost (covered_win ⟨_,.inr adj.symm⟩)
  refine ⟨z,mask,sm,bits,tail,?_,(bits _ hn).mp yz.symm,clear,
    h.marked mask tail (fun i => bits _ i.isLt),l⟩
  by_contra! none
  have off (i : Fin (8+t)) : z≠f i ∧ ¬G.Adj z (f i) := by
    have never (j) : ¬G.Adj z (f j) := by
      rw [contact h z mask tail bits]
      rintro ⟨u,_,v⟩
      have:=none u
      simp_all only [Bool.false_eq_true,not_false_eq_true]
    refine ⟨?_,never i⟩
    intro same
    let j : Fin (8+t):=⟨if i.val=0 then 1 else i.val-1,by have:=i.isLt;split <;> omega⟩
    apply never j
    rw [same,f.map_rel_iff,Op606Long.cycle_adjacency (by omega)]
    dsimp [j,Op606Long.cyclic];split <;> omega
  apply lost
  refine restore hc (by omega) hp f z off (x 8) ⟨⟨0,by omega⟩,(profile _).mpr (.inl rfl)⟩
    (fun i e => by have:=(profile i).mp e;omega) yz C D ⟨d,by omega⟩ ?_ ?_
  · intro i
    unfold C D
    rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [named,named]; exact h.go (moves j)
    · rw [guard,guard];exact .inl rfl
  intro i
  let u : Fin (8+t) := ⟨i.val+3,by have:=i.isLt;omega⟩ + ⟨d,by omega⟩
  have bounds : u.val<d ∨ d+3≤u.val := by
    have:=i.isLt
    unfold u
    rw [Fin.val_add];dsimp
    by_cases e : i.val+3+d<8+t
    · rw [Nat.mod_eq_of_lt e];omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)];omega
  change ∃ j, D j=f u
  unfold D
  rcases locate u with ⟨j,e⟩|⟨j,e⟩
  · have req : j.val<d ∨ d+3≤j.val := by
      rw [←e] at bounds
      dsimp [place] at bounds;split at bounds <;> omega
    obtain ⟨b,hb⟩:=sites j req
    exact ⟨slot t b,by rw [named,hb,h.base _ j.isLt,e]⟩
  · refine ⟨extra 8 h.size j,?_⟩
    rw [guard]
    unfold F fill;congr 1;exact Fin.ext e.symm
end Op606Guard.Switch

namespace Op606Guard.Switch
open Op606Rotation
set_option maxHeartbeats 4200000
variable {V : Type*} {G : SimpleGraph V} {t : Nat} {x : Nat → V}
  {f : SimpleGraph.cycleGraph (8+t) ↪g G}

theorem second [NeZero (8+t)] (hc : G.Connected) (hp : IsPkFree G (8+t))
    (h : View 5 f x 13 sh)
    (profile : ∀ i, G.Adj (x 8) (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (lose : ¬CopsCanWinFrom G (8+t-3) (Paired.first (by omega) f) (x 8))
    (deny : ∀ z, G.Adj z (x 10) ∨ G.Adj z (x 11) → (∃ i, G.Adj z (f i)) →
        (∀ i, G.Adj z (f i) → i.val<4) → False) : False := by
  obtain ⟨z,m,lt,bits,tail,⟨j,yes⟩,upper,safe,hz,lz⟩:=fire hc hp h (by decide) profile
    (firstLoss h _ rfl lose) out2 8 (by decide) (by decide) (by decide)
    ![3,4,5,6,7] (by decide) 0 (by decide) (by decide)
  have bad (i : Fin 8) (hi : 4≤ i.val) : m.testBit i.val=false := by
    obtain ⟨a,eq⟩:=(show ∀ i : Fin 8, 4≤ i.val → ∃ j, out2 j=i.val by decide) i hi
    rw [←eq];exact safe a
  have narrow (i) (e : G.Adj z (f i)) : i.val<4 := by
    obtain ⟨u,rfl,r⟩:=(contact h z m tail bits i).mp e
    have lo : u.val<4:=by by_contra! a;rw [bad _ a] at r; contradiction
    dsimp [place];split <;> omega
  have miss : ¬ (G.Adj z (x 10) ∨ G.Adj z (x 11)) := fun e =>
    deny z e ⟨place t 5 j,(contact h z m tail bits _).mpr ⟨j,rfl,yes⟩⟩ narrow
  have small : m<1024 := by
    have b10 : m.testBit 10=false := Bool.eq_false_iff.mpr
      (fun e => miss (.inl ((bits _ (by decide : 10<13)).mpr e)))
    have b11 : m.testBit 11=false := Bool.eq_false_iff.mpr
      (fun e => miss (.inr ((bits _ (by decide : 11<13)).mpr e)))
    have b12 : m.testBit 12=false := by rw [← show out2 ⟨0,by decide⟩=12 by decide];exact safe _
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at b10 b11 b12
    omega
  rcases check2 ⟨m,small⟩ upper bad ⟨j,yes⟩ with same|ok
  · change m=778 at same
    subst m
    exact sound tree hp hz lz check3
  · exact sound (rule2 m) hp hz lz ok

theorem forceH [NeZero (8+t)] (hc : G.Connected) (hp : IsPkFree G (8+t))
    (h : View 5 f x 12 sv)
    (profile : ∀ i, G.Adj (x 8) (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (lose : ¬CopsCanWinFrom G (8+t-3) (Paired.first (by omega) f) (x 8))
    (deny : ∀ z, G.Adj z (x 10) ∨ G.Adj z (x 11) → (∃ i, G.Adj z (f i)) →
        (∀ i, G.Adj z (f i) → i.val<4) → False)
    (deny25 : ∀ z, G.Adj z (x 10) ∨ G.Adj z (x 11) →
      ((∀ i, G.Adj z (f i) ↔ i.val=2 ∨ i.val=5) ∨
       (∀ i, G.Adj z (f i) ↔ i.val=1 ∨ i.val=2 ∨ i.val=5)) → False) :
    ∃ z, (∀ i, G.Adj z (f i) ↔ i.val=1 ∨ i.val=3 ∨ i.val=5) ∧
      ¬G.Adj (x 9) z ∧ G.Adj z (x 10) ∧ ¬G.Adj z (x 11) := by
  obtain ⟨z,m,lt,bits,tail,yes,upper,safe,hz,lz⟩:=fire hc hp h (by decide) profile
    (firstLoss h _ rfl lose) out1 2 (by decide) (by decide) (by decide)
    ![4,5,6,7,0] (by decide) 1 (by decide) (by decide)
  have info (i) := contact h z m tail bits i
  have translate (P : Nat → Prop) (bs : ∀ j : Fin 8, m.testBit j.val=true ↔ P j.val)
      (sm : ∀ j, P j → j≤5) (i) : G.Adj z (f i) ↔ P i.val := by
    rw [info]
    constructor
    · rintro ⟨j,rfl,e⟩
      have z' := (bs j).mp e
      dsimp [place];rwa [if_pos (sm _ z')]
    · intro e
      have hh:=sm _ e
      exact ⟨⟨i.val,by omega⟩,by apply Fin.ext;dsimp [place];split <;> omega,
        (bs ⟨i.val,by omega⟩).mpr e⟩
  rcases check1 ⟨m,lt⟩ upper safe yes with a|a|a|a|a|a|ok
  · change m=1322 at a
    subst m
    refine ⟨z,translate (fun j => j=1 ∨ j=3 ∨ j=5) (by decide) (by intro j hj;omega),
      ?_,(bits 10 (by decide)).mpr (by decide),?_⟩
    · rw [G.adj_comm,bits 9 (by decide)];decide
    · rw [bits 11 (by decide)];decide
  · change m=1326 at a
    subst m
    exfalso
    apply second hc hp hz
    · rw [Function.update_of_ne (by decide : (8:Nat)≠12)];exact profile
    · rw [Function.update_of_ne (by decide : (8:Nat)≠12)];exact lose
    · rw [Function.update_of_ne (by decide : (10:Nat)≠12),Function.update_of_ne (by decide : (11:Nat)≠12)]
      exact deny
  · change m=1318 at a
    subst m
    exact (deny25 z (.inl ((bits 10 (by decide)).mpr (by decide))) (.inr
      (translate (fun j => j=1 ∨ j=2 ∨ j=5) (by decide) (by intro j hj;omega)))).elim
  · change m=2342 at a
    subst m
    exact (deny25 z (.inr ((bits 11 (by decide)).mpr (by decide))) (.inr
      (translate (fun j => j=1 ∨ j=2 ∨ j=5) (by decide) (by intro j hj;omega)))).elim
  · change m=3366 at a
    subst m
    exact (deny25 z (.inl ((bits 10 (by decide)).mpr (by decide))) (.inr
      (translate (fun j => j=1 ∨ j=2 ∨ j=5) (by decide) (by intro j hj;omega)))).elim
  · change m=3364 at a
    subst m
    exact (deny25 z (.inl ((bits 10 (by decide)).mpr (by decide))) (.inl
      (translate (fun j => j=2 ∨ j=5) (by decide) (by intro j hj;omega)))).elim
  · exact (sound (rule1 m) hp hz lz ok).elim
end Op606Guard.Switch

namespace Op606Guard.Switch
open Op606Rotation
set_option maxHeartbeats 3600000
variable {V : Type*} {G : SimpleGraph V} {t : Nat} {f : SimpleGraph.cycleGraph (8+t) ↪g G}
theorem witnesses [NeZero (8+t)] (hc : G.Connected) (hp : IsPkFree G (8+t))
    (y g u v : V) (yg : G.Adj y g) (gu : G.Adj g u) (uv : G.Adj u v)
    (gv : ¬G.Adj g v) (yu : ¬G.Adj y u) (yv : ¬G.Adj y v)
    (Y : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (Gg : ∀ i, G.Adj g (f i) ↔ i.val=0 ∨ i.val=2 ∨ i.val=4)
    (U : ∀ i, ¬G.Adj u (f i)) (W : ∀ i, ¬G.Adj v (f i))
    (lose : ¬CopsCanWinFrom G (8+t-3) (Paired.first (by omega) f) y)
    (deny : ∀ z, G.Adj z u ∨ G.Adj z v → (∃ i, G.Adj z (f i)) →
        (∀ i, G.Adj z (f i) → i.val<4) → False)
    (deny25 : ∀ z, G.Adj z u ∨ G.Adj z v →
      ((∀ i, G.Adj z (f i) ↔ i.val=2 ∨ i.val=5) ∨
       (∀ i, G.Adj z (f i) ↔ i.val=1 ∨ i.val=2 ∨ i.val=5)) → False) :
    ∃ z, (∀ i, G.Adj z (f i) ↔ i.val=1 ∨ i.val=3 ∨ i.val=5) ∧
      ¬G.Adj g z ∧ G.Adj z u ∧ ¬G.Adj z v := by
  let x:=Function.update (sites 5 f (by decide)) 8 y
  have a:=start 5 f (by decide) (by decide)
  have A : View 5 f x 9 sy := by
    apply a.marked 11
    · intro j e;have:=(Y _).mp e;dsimp [fill] at this;omega
    intro i
    have bit : ∀ j : Fin 8, (11:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=1 ∨ j.val=3:=by decide
    rw [bit,a.base _ i.isLt,Y];dsimp [place];split <;>omega
  let X:=Function.update x 9 g
  have xy : x 8=y:=Function.update_self ..
  have B : View 5 f X 10 sg := by
    apply A.marked 277
    · intro j e;have:=(Gg _).mp e;dsimp [fill] at this;omega
    intro i
    have hi:=i.isLt
    have bit : ∀ j : Fin 9, (277:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=2 ∨ j.val=4 ∨ j.val=8:=by decide
    rw [bit]
    by_cases l : i.val<8
    · rw [A.base _ l,Gg];dsimp [place];split <;>omega
    rw [show i.val=8 by omega,xy];simp [yg.symm]
  let Z:=Function.update X 10 u
  have X8 : X 8=y:=by unfold X;rw [Function.update_of_ne (by decide : (8:Nat)≠9),xy]
  have X9 : X 9=g:=Function.update_self ..
  have C : View 5 f Z 11 su := by
    apply B.marked 512 (fun _ => U _)
    intro i
    have hi:=i.isLt
    have bit : ∀ j : Fin 10, (512:Nat).testBit j.val=true ↔ j.val=9:=by decide
    rw [bit]
    by_cases l : i.val<8
    · rw [B.base _ l];exact iff_of_false (U _) (by omega)
    rcases (show i.val=8 ∨ i.val=9 by omega) with e|e
    · rw [e,X8,G.adj_comm];simp [yu]
    · rw [e,X9];simp [gu.symm]
  have Z8 : Z 8=y:=by unfold Z;rw [Function.update_of_ne (by decide : (8:Nat)≠10),X8]
  have Z9 : Z 9=g:=by unfold Z;rw [Function.update_of_ne (by decide : (9:Nat)≠10),X9]
  have Z10 : Z 10=u:=Function.update_self ..
  have D : View 5 f (Function.update Z 11 v) 12 sv := by
    apply C.marked 1024 (fun _ => W _)
    intro i
    have hi:=i.isLt
    have bit : ∀ j : Fin 11, (1024:Nat).testBit j.val=true ↔ j.val=10:=by decide
    rw [bit]
    by_cases l : i.val<8
    · rw [C.base _ l];exact iff_of_false (W _) (by omega)
    rcases (show i.val=8 ∨ i.val=9 ∨ i.val=10 by omega) with e|e|e
    · rw [e,Z8,G.adj_comm];simp [yv]
    · rw [e,Z9,G.adj_comm];simp [gv]
    · rw [e,Z10];simp [uv.symm]
  have ans:=forceH hc hp D
  simp only [Function.update_self, Function.update_of_ne (by decide : (8:Nat)≠11),
    Function.update_of_ne (by decide : (9:Nat)≠11),Function.update_of_ne (by decide : (10:Nat)≠11),
    Z8,Z9,Z10] at ans
  exact ans Y lose deny deny25
end Op606Guard.Switch

namespace Op606Guard.Switch
open Op606Rotation
set_option maxHeartbeats 4600000
variable {V : Type*} {G : SimpleGraph V} {t : Nat}

theorem pin (G : SimpleGraph V) (hc : G.Connected) [NeZero (8+t)]
    (hp : IsPkFree G (8+t)) (f : SimpleGraph.cycleGraph (8+t) ↪g G)
    (R : Set V) (conn : (G.induce R).Preconnected)
    (far : ∀ x∈R, ∀ j, x≠f j ∧ ¬G.Adj x (f j))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (r : V) (hr : r∈R) (lose : ¬ CopsCanWinFrom G (8+t-3) (block f) r)
    (y g : V) (yg : G.Adj y g)
    (Y : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (Gg : ∀ i, G.Adj g (f i) ↔ i.val=0 ∨ i.val=2 ∨ i.val=4)
    (ly : ¬CopsCanWinFrom G (8+t-3) (Paired.first (by omega) f) y)
    (meet : ∃ x∈R, G.Adj g x) : False := by
  have hk : 8≤8+t:=by omega
  have seen : ∃ i, G.Adj g (f i) := ⟨⟨0,by omega⟩,(Gg _).mpr (.inl rfl)⟩
  have out : g∉R := by
    obtain ⟨i,e⟩:=seen
    exact fun h => (far _ h i).2 e
  have clean (x) (hx : x∈R) : ¬G.Adj y x := by
    intro e
    refine Hand.deny G hc hk hp f R conn far boundary r hr lose y
      ⟨⟨0,by omega⟩,(Y _).mpr (.inl rfl)⟩ ⟨x,hx,e.symm⟩ 0 ?_
    intro i a
    rw [sub_zero];have:=(Y _).mp a;omega
  let a : Fin (8+t):=⟨1,by omega⟩
  let C:=block (turn f a)
  let D : Fin (8+t-3) → V:=fun i => if i.val=0 then g else C i
  have cover (j : Fin (8+t)) (hj : j.val=0 ∨ 5≤j.val) : ∃ i, D i=f j := by
    let i : Fin (8+t-3):=⟨if j.val=0 then 8+t-4 else j.val-4,by have:=j.isLt;split <;>omega⟩
    have h : i.val≠0 := by dsimp [i];split <;> omega
    refine ⟨i,?_⟩
    unfold D;rw [if_neg h]
    change f (⟨i.val+3,by have:=i.isLt;omega⟩+a)=f j
    apply congrArg f;apply Fin.ext;rw [Fin.val_add];dsimp [a,i];split
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
    · rw [Nat.mod_eq_of_lt (by omega)];omega
  have d0 : D ⟨0,by omega⟩=g:=rfl
  apply lose
  apply Op606Gap.bring (by omega) hp f R far (fun q v => boundary q v.1 v.2) 1 _ r hr
  intro w hw
  unfold Op606Gap.orientation
  rw [show phase (8+t) 1=a from Op606FourSites.phase_eq (by omega) a]
  refine .step C w D ?_ ?_
  · intro i
    unfold D;split
    next h =>
      right
      have c4 : C i=f ⟨4,by omega⟩ := by
        change f (⟨i.val+3,by have:=i.isLt;omega⟩+a)=_
        apply congrArg f;apply Fin.ext;rw [Fin.val_add];dsimp [a];rw [Nat.mod_eq_of_lt (by omega)];omega
      rw [c4];exact ((Gg _).mpr (.inr (.inr rfl))).symm
    · exact .inl rfl
  intro v mv
  by_contra fail
  have safe (i) : ¬G.Adj v (D i):=fun e => fail (covered_win ⟨i,.inr e.symm⟩)
  have gv : ¬G.Adj g v := by rw [←d0];exact fun e => safe _ e.symm
  have hv : v∈R := by
    by_contra no
    have e:=mv.resolve_left (fun h => no (h ▸ hw))
    have edge : ∃ x∈R,G.Adj x v:=⟨w,hw,e⟩
    refine Hand.deny G hc hk hp f R conn far boundary r hr lose v (boundary _ no edge) edge a ?_
    intro i adj
    have good : 1≤ i.val ∧ i.val<5 := by
      by_contra bad
      obtain ⟨j,eq⟩:=cover i (by omega)
      exact safe j (eq.symm ▸ adj)
    rw [Fin.sub_val_of_le (show a≤ i from good.1)];dsimp [a];omega
  obtain ⟨u,hu,gu,uv⟩:=Hand.near hk hp f R conn far g out seen
    (fun i e => by have:=(Gg i).mp e;omega) meet v hv gv
  have take (z) (uz : G.Adj z u ∨ G.Adj z v) : ∃ x∈R,G.Adj x z := by
    rcases uz with e|e
    · exact ⟨u,hu,e.symm⟩
    · exact ⟨v,hv,e.symm⟩
  have deny (z) (uz : G.Adj z u ∨ G.Adj z v) (hit : ∃ i,G.Adj z (f i))
      (narrow : ∀ i, G.Adj z (f i) → i.val<4) : False := by
    refine Hand.deny G hc hk hp f R conn far boundary r hr lose z hit (take _ uz) 0 ?_
    simpa using narrow
  have deny25 (z) (uz : G.Adj z u ∨ G.Adj z v)
      (shape : (∀ i, G.Adj z (f i) ↔ i.val=2 ∨ i.val=5) ∨
       (∀ i, G.Adj z (f i) ↔ i.val=1 ∨ i.val=2 ∨ i.val=5)) : False := by
    rcases shape with S|S
    · refine Hand.deny G hc hk hp f R conn far boundary r hr lose z
        ⟨⟨2,by omega⟩,(S _).mpr (.inl rfl)⟩ (take _ uz) ⟨2,by omega⟩ ?_
      intro i adj
      have h:=(S i).mp adj
      rw [Fin.sub_val_of_le (show (⟨2,by omega⟩ : Fin (8+t))≤ i from show 2≤ i.val by omega)]
      dsimp;omega
    · apply lose
      apply Op606Gap.bring (by omega) hp f R far (fun q b => boundary q b.1 b.2) 1 _ r hr
      intro r' hr'
      unfold Op606Gap.orientation
      rw [show phase (8+t) 1=a from Op606FourSites.phase_eq (by omega) a]
      refine pk_free_hole_far_region_of_near_five_site_exit G hc hk hp (turn f a) R conn
        (fun x X i => far _ X (i+a)) ?_ z ?_ ?_ r' hr'
      · intro q nq qx
        obtain ⟨i,hi⟩:=boundary q nq qx
        exact ⟨i-a,by change G.Adj q (f (i-a+a));rwa [sub_add_cancel]⟩
      · intro i
        change G.Adj z (f (i+a)) ↔ _
        rw [S,Fin.val_add]
        dsimp [a]
        have:=i.isLt
        by_cases l : i.val+1<8+t
        · rw [Nat.mod_eq_of_lt l];omega
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
      · obtain ⟨x,hx,xz⟩:=take _ uz
        exact ⟨x,hx,xz.symm⟩
  obtain ⟨h,Hh,gh,hU,hv'⟩:=witnesses (f:=f) hc hp y g u v yg gu uv gv (clean u hu)
    (clean v hv) Y Gg (fun i => (far u hu i).2) (fun i => (far v hv i).2) ly deny deny25
  apply fail
  refine conclude hc hk hp f g h u v (fun i => (far u hu i).2) (far v hv)
    gu hU gh uv gv hv' Gg Hh D ?_
  intro i e
  unfold swap
  split_ifs
  · exact ⟨_,d0⟩
  · omega
  · apply cover;omega
end Op606Guard.Switch

theorem pk_free_middle_hole_near_loss_blocks_alternating_exit {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} (hk : 8≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (y g : V) (yg : G.Adj y g)
    (Y : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (Gg : ∀ i, G.Adj g (f i) ↔ i.val=0 ∨ i.val=2 ∨ i.val=4)
    (ly : ¬CopsCanWinFrom G (k-3) (fun i => if i.val=0 then f ⟨2,by omega⟩
      else Op606Rotation.block f i) y)
    (R : Set V) (conn : (G.induce R).Preconnected)
    (far : ∀ x∈R, ∀ j, x≠f j ∧ ¬G.Adj x (f j))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (meet : ∃ x∈R, G.Adj g x) (r : V) (hr : r∈R) :
    CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  obtain ⟨t,rfl⟩ : ∃ t, k=8+t := ⟨k-8,by omega⟩
  letI : NeZero (8+t):=⟨by omega⟩
  by_contra lose
  exact Op606Guard.Switch.pin G hc hp f R conn far boundary r hr lose y g yg Y Gg ly meet
