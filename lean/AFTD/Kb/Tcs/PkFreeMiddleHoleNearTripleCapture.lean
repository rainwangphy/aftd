import AFTD.Prelude
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleDominatedFarRegionOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeHoleMaximumGapGuardHandoff
import AFTD.Kb.Tcs.PkFreeMiddleHoleNearLossBlocksAlternatingExit
import AFTD.Kb.Tcs.PkFreeMiddleHoleLossRequiresBothAlternatingTriples
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeHoleFarRegionOfNearFiveSiteExit
import AFTD.Kb.Tcs.PkFreeHoleDominatedRegionLossExitOnAnyFourSites
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDoublePrivateDegree
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Bit

/-!
# pk_free_middle_hole_near_triple_capture

Topic: graphs   Node: eaa4d90aa5ba

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Remaining response to the first move in the middle-hole reduction at lengths at least eight.

For k at least eight, in a finite connected graph without an induced path on k vertices, take an induced k-cycle. A robber whose cycle neighbors are exactly 0, 1 and 3 can be caught by cops starting at site 2 and sites 4 through k−1.
-/

namespace Op606Guard.Return
open Op606Rotation
open Op606Tableau (Mem put)
set_option maxHeartbeats 4400000
variable {V : Type*} {G : SimpleGraph V} {k t n : Nat}

theorem restoreBlock [NeZero k] (hk : 8≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (r : V) (off : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (C D : Fin (k-3) → V) (s : Fin k)
    (move : ∀ i, D i=C i ∨ G.Adj (C i) (D i))
    (cover : ∀ i, ∃ j, D j=block (turn f s) i)
    (win : ∀ (R : Set V), r∈R → (G.induce R).Preconnected →
      (∀ x∈R, ∀ j, x≠f j ∧ ¬G.Adj x (f j)) →
      (∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i)) →
      ∀ w∈R, CopsCanWinFrom G (k-3) (block f) w) :
    CopsCanWinFrom G (k-3) C r := by
  obtain ⟨R,hr,conn,far,boundary⟩:=region f r off
  have far' (x) (hx : x∈R) i : x≠turn f s i ∧ ¬G.Adj x (turn f s i):=far x hx (i+s)
  have boundary' (q) (out : q∉R) (touch : ∃ x∈R, G.Adj x q) : ∃ i, G.Adj q (turn f s i) := by
    obtain ⟨j,hj⟩:=boundary q out touch
    exact ⟨j-s,by change G.Adj q (f (j-s+s));rwa [sub_add_cancel]⟩
  have inj : Function.Injective (block (turn f s)) := by
    intro i j e
    unfold block at e
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val ((turn f s).injective e)))
  refine .step C r D move ?_
  intro y mv
  apply rearrange inj cover
  by_cases hy : y∈R
  · apply Op606Gap.bring (by omega) hp (turn f s) R far' (fun q h => boundary' q h.1 h.2)
      (-s).val _ y hy
    intro w hw
    have eq : block (Op606Gap.orientation (turn f s) (-s).val)=block f := by
      unfold Op606Gap.orientation
      rw [Op606FourSites.phase_eq (by omega) (-s)]
      funext i
      change f ((⟨i.val+3,by have:=i.isLt;omega⟩ + -s)+s)=f _
      rw [add_assoc,neg_add_cancel,add_zero]
    rw [eq];exact win R hr conn far boundary w hw
  have edge:=mv.resolve_left (fun e => hy (e ▸ hr))
  obtain ⟨i,h⟩:=boundary_cover (by omega) hp (turn f s) (far' _ hr) edge (boundary' y hy ⟨r,hr,edge⟩)
  exact covered_win ⟨i,.inr h⟩

variable {f : SimpleGraph.cycleGraph (8+t) ↪g G} {x : Nat → V} {m : Mem}

theorem decode (h : View 5 f x n m) (a code : Nat) (ha : 8≤a) (an : a<n)
    (read : ∀ j : Fin 8, m a j.val=some (code.testBit j.val)) (i) :
    G.Adj (x a) (f i) ↔ ∃ j : Fin 8, place t 5 j=i ∧ code.testBit j.val=true := by
  have back (j : Fin 8) : G.Adj (x a) (f (place t 5 j)) ↔ code.testBit j.val=true := by
    rw [←h.base _ j.isLt,(h.graph _ _ _ (read j)).2.2]
    exact and_iff_left (.inr (by unfold seam endSite;norm_num;omega))
  constructor
  · intro e
    rcases Switch.locate i with ⟨j,rfl⟩|⟨j,r⟩
    · exact ⟨j,rfl,(back _).mp e⟩
    have pos : fill f 5 h.cut j=f i:=by unfold fill;congr 1;exact Fin.ext r.symm
    exact (h.clearTail a ha an j (pos.symm ▸ e)).elim
  · rintro ⟨j,rfl,r⟩;exact (back j).mpr r

abbrev shape (code o : Nat) :=
  code=19 ∨ (∃ j : Fin 8, code.testBit j.val=true) ∧
    ((o≤2 ∧ ∀ j : Fin 8, code.testBit j.val=true → o≤j.val ∧ j.val<o+4) ∨
     (∀ j : Fin 8, code.testBit j.val=true → j.val=7 ∨ j.val<3))

abbrev finish (m : Mem) (n : Nat) (p : Team 8) (r a code : Nat) (q : Team 8) (b d o : Nat) :=
  8≤r ∧ r<n ∧ 8≤a ∧ a<n ∧ m a r=some true ∧
  (∀ j : Fin 8, m r j.val=some false) ∧ (∀ j : Fin 8, m a j.val=some (code.testBit j.val)) ∧
  shape code o ∧ legal 8 5 m p q b ∧ d≤3 ∧
  (∀ j : Fin 8, j.val<d ∨ d+3≤j.val → ∃ i, q i=j.val)

theorem resolve [NeZero (8+t)] (hc : G.Connected) (hp : IsPkFree G (8+t))
    (h : View 5 f x n m) {p r a code q b d o}
    (l : Loss 5 f h.cut x p r) (ok : finish m n p r a code q b d o) : False := by
  obtain ⟨hr,rn,ha,an,adj,clear,read,sh,moves,hd,sites⟩:=ok
  have ar : G.Adj (x a) (x r):=(h.graph _ _ _ adj).2.2.mpr
    ⟨rfl,.inr (by unfold seam endSite;norm_num;omega)⟩
  have off (i : Fin (8+t)) : x r≠f i ∧ ¬G.Adj (x r) (f i) := by
    have miss (j) : ¬G.Adj (x r) (f j) := by
      rw [decode h r 0 hr rn (by simpa using clear)]
      simp
    refine ⟨?_,miss i⟩
    intro e
    let j : Fin (8+t):=⟨if i.val=0 then 1 else i.val-1,by have:=i.isLt;split <;>omega⟩
    apply miss j
    rw [e,f.map_rel_iff,Op606Long.cycle_adjacency (by omega)]
    dsimp [j,Op606Long.cyclic];split <;>omega
  let F:=fill f 5 h.cut
  let D:=roster x F q
  obtain ⟨perm,go⟩:=h.deck p q b moves
  apply l
  refine restoreBlock (by omega) hp f (x r) off _ (fun i => D (perm i)) ⟨d,by omega⟩ go ?_ ?_
  · intro i
    suffices ∃ j, D j=block (turn f ⟨d,by omega⟩) i by
      obtain ⟨j,e⟩:=this
      exact ⟨perm.symm j,by rwa [Equiv.apply_symm_apply]⟩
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
    rcases Switch.locate u with ⟨j,e⟩|⟨j,e⟩
    · have req : j.val<d ∨ d+3≤j.val := by
        rw [←e] at bounds
        dsimp [place] at bounds;split at bounds <;> omega
      obtain ⟨b,hb⟩:=sites j req
      exact ⟨slot t b,by rw [named,hb,h.base _ j.isLt,e]⟩
    · refine ⟨extra 8 h.size j,?_⟩
      rw [guard]
      unfold F fill;congr 1;exact Fin.ext e.symm
  intro R inR conn far boundary w hw
  have desc:=decode h a code ha an read
  rcases sh with eq|⟨⟨j,bj⟩,small⟩
  · refine pk_free_hole_far_region_of_near_five_site_exit G hc (by omega) hp f R conn far boundary
      (x a) ?_ ⟨_,inR,ar⟩ w hw
    intro i
    rw [desc,eq]
    have bit : ∀ j : Fin 8,(19:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=1 ∨ j.val=4:=by decide
    constructor
    · rintro ⟨j,rfl,v⟩;have:=(bit _).mp v;dsimp [place];split <;>omega
    rintro (v|v|v)
    · exact ⟨⟨0,by decide⟩,by apply Fin.ext;dsimp [place];omega,by decide⟩
    · exact ⟨⟨1,by decide⟩,by apply Fin.ext;dsimp [place];omega,by decide⟩
    · exact ⟨⟨4,by decide⟩,by apply Fin.ext;dsimp [place];omega,by decide⟩
  by_contra bad
  have hit : ∃ i,G.Adj (x a) (f i):=⟨_,(desc _).mpr ⟨j,rfl,bj⟩⟩
  have deny:=Hand.deny G hc (by omega) hp f R conn far boundary w hw bad (x a) hit ⟨_,inR,ar.symm⟩
  rcases small with ⟨lo,rng⟩|rng
  · apply deny ⟨o,by omega⟩
    intro i e
    obtain ⟨u,rfl,v⟩:=(desc _).mp e
    have:=rng u v
    rw [Fin.sub_val_of_le (by change o≤(place t 5 u).val;dsimp [place];split <;>omega)]
    dsimp [place];split <;>omega
  let s : Fin (8+t):=⟨7+t,by omega⟩
  apply deny s
  intro i e
  obtain ⟨u,rfl,v⟩:=(desc _).mp e
  have:=rng u v
  by_cases z : s≤place t 5 u
  · rw [Fin.sub_val_of_le z];have:=(place t 5 u).isLt;dsimp [s];omega
  rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge z)]
  change ¬7+t≤(place t 5 u).val at z
  dsimp [s,place] at z ⊢;split_ifs at z ⊢ <;> omega
end Op606Guard.Return

namespace Op606Guard.Return
open Op606Tableau (Mem put)
set_option maxRecDepth 16000
set_option maxHeartbeats 19000000

inductive Tree where
  | path (w : Fin 8 → Nat) (c : Nat) (rev : Bool)
  | branch (i j : Nat) (yes no : Tree)
  | next (q : Team 8) (a : Nat) (child : Tree)
  | far (a code : Nat) (q : Team 8) (b d o : Nat)

variable {V : Type*} {G : SimpleGraph V} {t n : Nat}
  {f : SimpleGraph.cycleGraph (8+t) ↪g G} {x : Nat → V} {m : Mem}

def test (tree : Tree) (m : Mem) (n : Nat) (p : Team 8) (r : Nat) : Bool :=
  match tree with
  | .path w c rev => check 5 (.path w c rev) m n p r
  | .branch i j y z => decide (8 ≤ i ∧ i<n ∧ j<n) &&
      test y (put m i j true) n p r && test z (put m i j false) n p r
  | .next q a child =>
    decide (r<n ∧ (∀ i, q i<n) ∧ legal 8 5 m p q a ∧ hit 8 5 m q r) &&
    test child (after 8 m n r q) (n+1) q n
  | .far a code q b d o => decide (finish m n p r a code q b d o)

theorem correct [NeZero (8+t)] (tree : Tree) {p r} (hc : G.Connected)
    (hp : IsPkFree G (8+t)) (h : View 5 f x n m)
    (lose : Loss 5 f h.cut x p r) (ok : test tree m n p r=true) : False := by
  induction tree generalizing x n m p r with
  | path w c rev => exact sound (.path w c rev) hp h lose ok
  | branch i j y z iy iz =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hi,u,v⟩,hy⟩,hz⟩:=ok
    by_cases e : G.Adj (x i) (x j)
    · exact iy (h.set u v hi (by simp [e])) lose hy
    · exact iz (h.set u v hi (by simp [e])) lose hz
  | next q a child ih =>
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hr,bd,go,ht⟩,sub⟩:=ok
    obtain ⟨y,h',l⟩:=h.advance lose q a hr bd go ht
    exact ih h' l sub
  | far a code q b d o =>
    rw [test,decide_eq_true_eq] at ok
    exact resolve hc hp h lose ok
end Op606Guard.Return

namespace Op606Guard.Return
set_option maxRecDepth 16000
set_option maxHeartbeats 80000000
def team : Team 8 := ![2,3,5,6,7]
def data := mark Switch.sy 9 275
def step0 : Tree := (.branch 15 7 (.path ![1,2,3,14,15,7,6,5] 6 true) (.branch 15 4 (.branch 15 13 (.path ![1,2,13,15,4,5,6,7] 5 false) (.path ![1,2,13,14,15,4,5,6] 6 false)) (.branch 15 0 (.path ![6,5,4,3,2,1,0,15] 0 true) (.far 14 9 ![0,1,2,6,7] 3 3 0))))
def step1 : Tree := (.branch 14 7 (.path ![1,2,13,14,7,6,5,4] 5 true) (.branch 14 0 (.branch 14 3 (.next ![1,2,3,5,6] 8 step0) (.path ![6,5,4,3,2,1,0,14] 0 true)) (.branch 14 3 (.path ![5,6,7,0,1,2,3,14] 0 false) (.far 13 13 ![1,0,5,6,7] 3 2 0))))
def step2 : Tree := (.branch 15 6 (.path ![0,1,2,14,15,6,5,4] 5 true) (.branch 15 3 (.branch 15 13 (.path ![1,0,13,15,3,4,5,6] 6 false) (.path ![1,0,13,14,15,3,4,5] 7 false)) (.branch 15 7 (.path ![15,7,0,1,2,3,4,5] 7 false) (.far 14 132 ![7,0,1,5,6] 4 2 7))))
def step3 : Tree := (.branch 14 6 (.path ![1,0,13,14,6,5,4,3] 4 true) (.branch 14 7 (.branch 14 2 (.next ![0,1,2,4,5] 8 step2) (.path ![14,7,0,1,2,3,4,5] 7 false)) (.path ![3,4,5,6,7,0,13,14] 2 false)))
def step4 : Tree := (.branch 16 6 (.path ![0,1,2,15,16,6,5,4] 5 true) (.branch 16 3 (.branch 16 14 (.path ![1,0,14,16,3,4,5,6] 6 false) (.path ![1,0,14,15,16,3,4,5] 7 false)) (.branch 16 7 (.path ![16,7,0,1,2,3,4,5] 7 false) (.far 15 132 ![7,0,1,5,6] 4 2 7))))
def step5 : Tree := (.branch 15 6 (.path ![1,0,14,15,6,5,4,3] 4 true) (.branch 15 7 (.branch 15 2 (.next ![0,1,2,4,5] 8 step4) (.path ![15,7,0,1,2,3,4,5] 7 false)) (.path ![3,4,5,6,7,0,14,15] 2 false)))
def step6 : Tree := (.branch 14 7 (.path ![1,8,3,13,14,7,6,5] 6 true) (.branch 14 4 (.branch 14 12 (.branch 14 2 (.path ![8,1,2,14,4,5,6,7] 5 false) (.path ![2,1,12,14,4,5,6,7] 5 false)) (.path ![1,12,13,14,4,5,6,7] 5 false)) (.branch 14 0 (.branch 14 2 (.next ![0,1,3,4,5] 4 step5) (.path ![6,5,4,3,2,1,0,14] 0 true)) (.branch 14 2 (.path ![4,5,6,7,0,1,2,14] 1 false) (.far 13 9 ![0,1,2,6,7] 3 3 0)))))
def step7 : Tree := (.branch 13 7 (.branch 13 2 (.path ![8,1,2,13,7,6,5,4] 5 true) (.path ![2,1,12,13,7,6,5,4] 5 true)) (.branch 13 0 (.branch 13 2 (.branch 13 3 (.next ![2,1,4,5,6] 8 step1) (.next ![0,1,3,4,5] 4 step3)) (.branch 13 3 (.next ![1,8,3,5,6] 8 step6) (.path ![6,5,4,3,2,1,0,13] 0 true))) (.path ![4,5,6,7,0,1,12,13] 1 false)))
def step8 : Tree := (.branch 12 2 (.path ![2,12,11,4,9,0,7,6] 7 true) (.branch 12 5 (.branch 12 3 (.path ![2,3,12,5,6,7,0,9] 3 false) (.path ![0,7,6,5,12,11,3,2] 2 true)) (.branch 12 8 (.branch 12 1 (.next ![1,8,4,5,6] 3 step7) (.branch 12 3 (.path ![5,6,7,0,1,2,3,12] 0 false) (.far 8 11 ![7,4,3,5,6] 3 0 0))) (.path ![8,0,7,6,5,4,11,12] 3 true))))
def step9 : Tree := (.branch 12 3 (.path ![3,12,11,1,0,7,6,5] 6 true) (.branch 12 2 (.branch 12 9 (.path ![3,2,12,9,0,7,6,5] 6 true) (.path ![3,2,12,11,9,0,7,6] 7 true)) (.branch 12 4 (.path ![12,4,3,2,1,0,7,6] 7 true) (.far 11 18 ![7,0,4,5,6] 3 1 1))))
def step10 : Tree := (.branch 14 4 (.path ![4,14,13,2,1,0,7,6] 7 true) (.branch 14 3 (.branch 14 12 (.path ![4,3,14,12,1,0,7,6] 7 true) (.path ![3,14,13,12,1,0,7,6] 7 true)) (.branch 14 5 (.path ![3,2,1,0,7,6,5,14] 5 true) (.far 13 36 ![7,0,1,5,6] 3 2 2))))
def step11 : Tree := (.branch 13 4 (.path ![3,4,13,12,1,0,7,6] 7 true) (.branch 13 2 (.branch 13 5 (.next ![0,1,2,6,7] 8 step10) (.path ![4,5,6,7,0,1,2,13] 1 false)) (.branch 13 5 (.path ![3,2,1,0,7,6,5,13] 5 true) (.branch 13 11 (.far 11 18 ![7,0,4,5,6] 3 1 1) (.branch 13 9 (.far 9 19 ![7,0,4,5,6] 3 1 0) (.path ![13,12,11,4,9,0,7,6] 7 true))))))
def step12 : Tree := (.branch 12 2 (.path ![2,12,11,4,9,0,7,6] 7 true) (.branch 12 5 (.branch 12 3 (.path ![2,3,12,5,6,7,0,9] 3 false) (.branch 12 1 (.next ![0,1,3,6,7] 8 step11) (.path ![3,2,1,0,7,6,5,12] 5 true))) (.branch 12 8 (.branch 12 1 (.next ![1,8,4,5,6] 3 step7) (.branch 12 3 (.path ![5,6,7,0,1,2,3,12] 0 false) (.far 8 11 ![7,4,3,5,6] 3 0 0))) (.path ![8,0,7,6,5,4,11,12] 3 true))))
def step13 : Tree := (.branch 14 7 (.path ![1,2,3,13,14,7,6,5] 6 true) (.branch 14 4 (.branch 14 12 (.path ![1,2,12,14,4,5,6,7] 5 false) (.path ![1,2,12,13,14,4,5,6] 6 false)) (.branch 14 0 (.path ![6,5,4,3,2,1,0,14] 0 true) (.far 13 9 ![0,1,2,6,7] 3 3 0))))
def step14 : Tree := (.branch 13 7 (.path ![1,2,12,13,7,6,5,4] 5 true) (.branch 13 0 (.branch 13 3 (.next ![1,2,3,5,6] 8 step13) (.path ![6,5,4,3,2,1,0,13] 0 true)) (.branch 13 3 (.path ![5,6,7,0,1,2,3,13] 0 false) (.far 12 13 ![1,0,5,6,7] 3 2 0))))
def step15 : Tree := (.branch 14 6 (.path ![0,1,2,13,14,6,5,4] 5 true) (.branch 14 3 (.branch 14 12 (.path ![1,0,12,14,3,4,5,6] 6 false) (.path ![1,0,12,13,14,3,4,5] 7 false)) (.branch 14 7 (.path ![14,7,0,1,2,3,4,5] 7 false) (.far 13 132 ![7,0,1,5,6] 4 2 7))))
def step16 : Tree := (.branch 13 6 (.path ![1,0,12,13,6,5,4,3] 4 true) (.branch 13 7 (.branch 13 2 (.next ![0,1,2,4,5] 8 step15) (.path ![13,7,0,1,2,3,4,5] 7 false)) (.path ![3,4,5,6,7,0,12,13] 2 false)))
def step17 : Tree := (.branch 13 7 (.path ![1,8,3,12,13,7,6,5] 6 true) (.branch 13 4 (.branch 13 11 (.path ![7,6,5,4,13,11,1,8] 1 true) (.path ![1,11,12,13,4,5,6,7] 5 false)) (.branch 13 0 (.branch 13 2 (.next ![0,1,3,4,5] 4 step3) (.path ![6,5,4,3,2,1,0,13] 0 true)) (.branch 13 2 (.path ![4,5,6,7,0,1,2,13] 1 false) (.far 12 9 ![0,1,2,6,7] 3 3 0)))))
def step18 : Tree := (.branch 12 7 (.path ![4,5,6,7,12,11,1,8] 1 false) (.branch 12 0 (.branch 12 2 (.branch 12 3 (.next ![2,1,4,5,6] 8 step14) (.next ![0,1,3,4,5] 4 step16)) (.branch 12 3 (.next ![1,8,3,5,6] 8 step17) (.path ![6,5,4,3,2,1,0,12] 0 true))) (.path ![4,5,6,7,0,1,11,12] 1 false)))
def step19 : Tree := (.branch 11 4 (.branch 11 2 (.path ![2,11,4,5,6,7,0,8] 3 false) (.branch 11 1 (.branch 11 3 (.branch 11 9 (.path ![2,3,11,9,0,7,6,5] 6 true) (.next ![0,9,4,6,7] 8 step8)) (.branch 11 9 (.next ![0,1,5,6,7] 8 step9) (.next ![0,9,4,6,7] 8 step12))) (.path ![2,1,0,7,6,5,4,11] 4 true))) (.branch 11 1 (.next ![1,8,4,5,6] 3 step18) (.branch 11 3 (.path ![1,0,7,6,5,4,3,11] 3 true) (.branch 11 2 (.path ![4,5,6,7,0,1,2,11] 1 false) (.far 10 133 ![7,3,4,5,6] 3 0 7)))))
def step20 : Tree := (.branch 11 4 (.branch 11 2 (.path ![2,11,4,5,6,7,0,8] 3 false) (.branch 11 1 (.branch 11 3 (.branch 11 9 (.path ![2,3,11,9,0,7,6,5] 6 true) (.next ![0,9,4,6,7] 8 step8)) (.branch 11 9 (.next ![0,1,5,6,7] 8 step9) (.next ![0,9,4,6,7] 8 step12))) (.path ![2,1,0,7,6,5,4,11] 4 true))) (.branch 11 1 (.next ![1,8,4,5,6] 3 step18) (.branch 11 3 (.path ![1,0,7,6,5,4,3,11] 3 true) (.branch 11 2 (.path ![4,5,6,7,0,1,2,11] 1 false) (.far 10 132 ![7,3,4,5,6] 3 0 7)))))
def step21 : Tree := (.branch 12 7 (.path ![1,2,3,11,12,7,6,5] 6 true) (.branch 12 4 (.branch 12 10 (.path ![1,2,10,12,4,5,6,7] 5 false) (.path ![1,2,10,11,12,4,5,6] 6 false)) (.branch 12 0 (.path ![6,5,4,3,2,1,0,12] 0 true) (.far 11 9 ![0,1,2,6,7] 3 3 0))))
def step22 : Tree := (.branch 11 7 (.path ![1,2,10,11,7,6,5,4] 5 true) (.branch 11 3 (.branch 11 0 (.next ![1,2,3,5,6] 8 step21) (.path ![5,6,7,0,1,2,3,11] 0 false)) (.path ![7,6,5,4,3,2,10,11] 1 true)))
def step23 : Tree := (.branch 10 2 (.branch 10 7 (.branch 10 8 (.branch 10 0 (.next ![0,8,5,6,7] 3 step19) (.next ![0,8,5,6,7] 3 step20)) (.path ![8,1,2,10,7,6,5,4] 5 true)) (.branch 10 0 (.branch 10 8 (.next ![1,2,4,5,6] 8 step22) (.next ![1,2,4,5,6] 8 step22)) (.path ![4,5,6,7,0,1,2,10] 1 false))) (.branch 10 7 (.path ![1,2,3,4,5,6,7,10] 4 false) (.branch 10 0 (.path ![6,5,4,3,2,1,0,10] 0 true) (.far 9 19 ![0,4,5,6,7] 3 1 0))))
def tree : Tree := (.next ![1,3,4,5,6] 3 step23)

theorem verified : test tree data 10 team 9 = true := by decide +kernel
end Op606Guard.Return

namespace Op606Guard.Return
open Op606Rotation
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
variable {V : Type*} {G : SimpleGraph V} {t : Nat}
  {f : SimpleGraph.cycleGraph (8+t) ↪g G} {x : Nat → V}

def initialPlay (m : Nat) : Tree :=
  if m=258 then .path ![3,4,5,6,7,0,1,9] 2 false else
  if m=272 then .path ![2,1,0,7,6,5,4,9] 4 true else
  if m=273 then .path ![2,1,8,9,4,5,6,7] 5 false else
  .path ![2,3,4,5,6,7,0,9] 3 false
def weak := mark Switch.sy 9 274
def aligned : Team 8 := ![2,3,4,5,6]
def fixPlay (m : Nat) : Tree :=
  if m=512 ∨ m=768 then .far 9 18 ![3,4,5,6,7] 3 0 1 else
  if m=514 ∨ m=770 then .path ![3,4,5,6,7,0,1,10] 2 false else
  if m=640 ∨ m=641 ∨ m=896 ∨ m=897 then .path ![1,2,3,4,5,6,7,10] 4 false else
  if m=642 ∨ m=643 then .path ![2,3,8,9,10,7,6,5] 6 true else
  .path ![2,3,4,5,6,7,0,10] 3 false

theorem allowed : ∀ n : Fin 512, let m:=n.val
    m.testBit 8=true → (∀ i, m.testBit (team i)=false) →
    (∃ j : Fin 8, m.testBit j.val=true) →
    m=274 ∨ m=275 ∨ test (initialPlay m) (mark Switch.sy 9 m) 10 team 9=true := by decide +kernel

theorem repaired : ∀ n : Fin 1024, let m:=n.val
    m.testBit 9=true → (∀ i, m.testBit (aligned i)=false) →
    m=898 ∨ m=899 ∨ test (fixPlay m) (mark weak 10 m) 11 aligned 10=true := by decide +kernel

theorem pursue [NeZero (8+t)] (hc : G.Connected) (hp : IsPkFree G (8+t))
    (h : View 5 f x 10 weak) (l : Loss 5 f h.cut x team 9) :
    ∃ u, G.Adj u (x 8) ∧ G.Adj u (x 9) ∧
      ∀ i : Fin (8+t), i.val≠0 → (G.Adj u (f i) ↔ i.val=1 ∨ i.val+1=8+t) := by
  obtain ⟨u,hu,lu⟩:=h.advance l aligned 3 (by decide) (by decide) (by decide) (by decide)
  have tail (j) : ¬G.Adj u (fill f 5 h.cut j) := by
    have:=hu.clearTail 10 (by decide) (by decide) j
    rwa [Function.update_self] at this
  obtain ⟨m,lt,bits⟩:=encode 10 (fun i => G.Adj u (x i))
  have up : m.testBit 9=true := by
    have e:=(hu.graph 10 9 true (by decide)).2.2.mpr ⟨rfl,.inr (by decide)⟩
    rw [Function.update_self,Function.update_of_ne (by decide : (9:Nat)≠10)] at e
    exact (bits 9 (by decide)).mp e
  have avoid (i) : m.testBit (aligned i)=false := by
    have bound : aligned i<10 := (show ∀ i, aligned i<10 by decide) i
    apply Bool.eq_false_iff.mpr
    intro e
    apply lu
    refine covered_win ⟨slot t i,.inr ?_⟩
    rw [named,Function.update_self,Function.update_of_ne (ne_of_lt bound)]
    exact ((bits _ bound).mpr e).symm
  have pat : m=898 ∨ m=899 := by
    rcases repaired ⟨m,lt⟩ up avoid with e|e|ok
    · exact .inl e
    · exact .inr e
    exact (correct (fixPlay m) hc hp (h.marked m tail (fun i => bits _ i.isLt)) lu ok).elim
  refine ⟨u,(bits _ (by decide : 8<10)).mpr ?_,(bits _ (by decide : 9<10)).mpr up,?_⟩
  · rcases pat with rfl|rfl <;> decide
  intro i hi
  rw [Switch.contact h u m tail bits]
  have form : ∀ j : Fin 8, j.val≠0 → (m.testBit j.val=true ↔ j.val=1 ∨ j.val=7) := by
    rcases pat with rfl|rfl <;> decide
  constructor
  · rintro ⟨j,rfl,e⟩
    have t' := (form j (by dsimp [place] at hi;split at hi <;>omega)).mp e
    dsimp [place];split <;> omega
  rintro (e|e)
  · exact ⟨⟨1,by decide⟩,by apply Fin.ext;dsimp [place];omega,(form _ (by decide)).mpr (.inl rfl)⟩
  · exact ⟨⟨7,by decide⟩,by apply Fin.ext;dsimp [place];omega,(form _ (by decide)).mpr (.inr rfl)⟩

theorem changeSite [NeZero (8+t)] (hc : G.Connected) (hp : IsPkFree G (8+t))
    (h : View 5 f x 10 weak) (l : Loss 5 f h.cut x team 9)
    (Y : ∀ i, G.Adj (x 8) (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (Z : ∀ i, G.Adj (x 9) (f i) ↔ i.val=1 ∨ i.val=4)
    (yz : G.Adj (x 8) (x 9)) : False := by
  obtain ⟨u,uy,uz,profile⟩:=pursue hc hp h l
  have outside (i) : u≠f i := by
    intro eq
    rw [eq] at uz
    have a:=(Z i).mp uz.symm
    have b:=(profile ⟨1,by omega⟩ (by change (1:Nat)≠0;decide)).mpr (.inl rfl)
    rw [eq,f.map_rel_iff,Op606Long.cycle_adjacency (by omega)] at b
    dsimp [Op606Long.cyclic] at b;omega
  obtain ⟨F,zero,agree⟩:=Op606Double.swapHole f ⟨0,by omega⟩ u outside (by
    intro i e
    rw [profile i (fun b => e (Fin.ext b)),Op606Long.cycle_adjacency (by omega)]
    dsimp [Op606Long.cyclic];omega)
  have Y' (i) : G.Adj (x 8) (F i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3 := by
    by_cases e : i=⟨0,by omega⟩
    · subst i;rw [zero];exact iff_of_true uy.symm (.inl rfl)
    rw [agree _ e,Y]
  have Z' (i) : G.Adj (x 9) (F i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=4 := by
    by_cases e : i=⟨0,by omega⟩
    · subst i;rw [zero];exact iff_of_true uz.symm (.inl rfl)
    have hi : i.val≠0:=fun e' => e (Fin.ext e')
    rw [agree _ e,Z];omega
  let a:=start 5 F (by decide) (by decide)
  let X:=Function.update (sites 5 F (by decide)) 8 (x 8)
  have A : View 5 F X 9 Switch.sy := by
    apply a.marked 11
    · intro j e;have:=(Y' _).mp e;dsimp [fill] at this;omega
    intro i
    have bit : ∀ j : Fin 8, (11:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=1 ∨ j.val=3:=by decide
    rw [bit,a.base _ i.isLt,Y'];dsimp [place];split <;> omega
  let B:=Function.update X 9 (x 9)
  have H : View 5 F B 10 data := by
    apply A.marked 275
    · intro j e;have:=(Z' _).mp e;dsimp [fill] at this;omega
    intro i
    have hi:=i.isLt
    have bit : ∀ j : Fin 9, (275:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=1 ∨ j.val=4 ∨ j.val=8:=by decide
    rw [bit]
    by_cases lo : i.val<8
    · rw [A.base _ lo,Z'];dsimp [place];split <;> omega
    rw [show i.val=8 by omega,show X 8=x 8 from Function.update_self ..];simp [yz.symm]
  refine correct tree hc hp H ?_ verified
  have same : roster B (fill F 5 H.cut) team=roster x (fill f 5 h.cut) team := by
    funext i
    rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
    · have lim:=(show ∀ i, team i<8 ∧ 1≤team i by decide) j
      rw [named,named,H.base _ lim.1,h.base _ lim.1]
      apply agree;intro e
      have:=congrArg Fin.val e
      dsimp [place] at this;split at this <;>omega
    rw [guard,guard]
    apply agree;intro e
    have:=congrArg Fin.val e;dsimp at this;omega
  unfold Loss
  rw [same,show B 9=x 9 from Function.update_self ..]
  exact l
end Op606Guard.Return

namespace Op606Guard.Return
open Op606Rotation
set_option maxHeartbeats 4000000
variable {V : Type*} {G : SimpleGraph V} {t : Nat}
theorem capture [NeZero (8+t)] (hc : G.Connected) (hp : IsPkFree G (8+t))
    (f : SimpleGraph.cycleGraph (8+t) ↪g G) (y : V)
    (Y : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3)
    (lose : ¬CopsCanWinFrom G (8+t-3) (Paired.first (by omega) f) y) : False := by
  let x:=Function.update (sites 5 f (by decide)) 8 y
  have a:=start 5 f (by decide) (by decide)
  have h : View 5 f x 9 Switch.sy := by
    apply a.marked 11
    · intro j e;have:=(Y _).mp e;dsimp [fill] at this;omega
    intro i
    have bit : ∀ j : Fin 8, (11:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=1 ∨ j.val=3:=by decide
    rw [bit,a.base _ i.isLt,Y];dsimp [place];split <;> omega
  have xy : x 8=y:=Function.update_self ..
  obtain ⟨z,m,lt,bits,tail,touch,upper,safe,hz,lz⟩:=Switch.fire hc hp h (by decide)
    (by rwa [xy]) (Switch.firstLoss h _ xy lose)
    team 8 (by decide) (by decide) (by decide)
    ![3,4,5,6,7] (by decide) 0 (by decide) (by decide)
  rcases allowed ⟨m,lt⟩ upper safe touch with e|e|ok
  · change m=274 at e
    subst m
    apply changeSite hc hp hz lz
    · rw [Function.update_of_ne (by decide : (8:Nat)≠9),xy];exact Y
    · intro i
      rw [Function.update_self,Switch.contact h z 274 tail bits]
      have bit : ∀ j : Fin 8, (274:Nat).testBit j.val=true ↔ j.val=1 ∨ j.val=4:=by decide
      constructor
      · rintro ⟨j,rfl,b⟩
        have:=(bit _).mp b;dsimp [place];split <;>omega
      rintro (b|b)
      · exact ⟨⟨1,by decide⟩,by apply Fin.ext;dsimp [place];omega,by decide⟩
      · exact ⟨⟨4,by decide⟩,by apply Fin.ext;dsimp [place];omega,by decide⟩
    rw [Function.update_self,Function.update_of_ne (by decide : (8:Nat)≠9)]
    exact ((bits _ (by decide : 8<9)).mpr upper).symm
  · change m=275 at e
    subst m
    exact correct tree hc hp hz lz verified
  · exact correct (initialPlay m) hc hp hz lz ok
end Op606Guard.Return

theorem pk_free_middle_hole_near_triple_capture {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} (hk : 8≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (y : V)
    (profile : ∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3) :
    CopsCanWinFrom G (k-3) (fun i => if i.val=0 then f ⟨2,by omega⟩ else Op606Rotation.block f i) y := by
  obtain ⟨t,rfl⟩ : ∃ t, k=8+t := ⟨k-8,by omega⟩
  letI : NeZero (8+t):=⟨by omega⟩
  by_contra lose
  exact Op606Guard.Return.capture hc hp f y profile lose
