import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfSiteMeetingNonantipodalExits
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberAntipodalExits
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# pk_free_six_hole_singleton_loss_requires_every_antipodal_exit

Topic: graphs   Node: 0d0b2cdbc3bc

Provenance: helper lemma. Structural lemma for OP-606, arXiv:2610.36290, Conjecture 1.1. From a tight four-site gate, place two site cops to force the exact antipodal pair in at most two gate deployments, certified by forbidden induced paths. Rotate to the other pairs.

In a connected graph without an induced path on six vertices fix an induced six-cycle with a robber outside it and no cycle neighbor. Suppose every robber neighbor touches the cycle. If three cops on sites 3, 4, 5 lose, every antipodal pair occurs as the entire cycle neighborhood of some robber neighbor.
-/

namespace Op606Force

def sign {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (z : V) (m : Nat) :=
  ∀ i : Fin 6, G.Adj z (f i) ↔ m.testBit i.val=true

noncomputable def number {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (z : V) : Fin 64 := by
  classical
  exact ⟨Nat.ofBits (fun i : Fin 6 => decide (G.Adj z (f i))),Nat.ofBits_lt_two_pow _⟩

theorem numbered {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (z : V) : sign f z (number f z).val := by
  classical
  intro i
  simp [number,Nat.testBit_ofBits_lt, i.isLt]

def first : Fin 3 → Nat := ![11,13,15]
def leftSite (_ : Fin 3) : Fin 6 := 1
def rightSite : Fin 3 → Fin 6 := ![2,2,4]

def edge (p q a b : Nat) : Bool :=
  let i:=min a b
  let j:=max a b
  if i=j then false
  else if j<6 then decide (j=i+1 ∨ (i=0 ∧ j=5))
  else if i<6 then if j=7 then p.testBit i else if j=8 then q.testBit i else false
  else decide (i=6)

def mark {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (r p q : V) : Fin 9 → V :=
  ![f 0,f 1,f 2,f 3,f 4,f 5,r,p,q]

def witness (w : Fin 3) (q : Fin 64) : Fin 6 → Fin 9 :=
  match w.val,q.val with
  | 0,1 => ![2,3,4,5,0,8]
  | 0,8 => ![0,1,2,3,8,6]
  | 0,16 => ![0,1,2,3,4,8]
  | 0,17 => ![1,2,3,4,8,6]
  | 0,24 => ![0,1,2,3,8,6]
  | 0,25 => ![1,7,6,8,4,5]
  | 0,32 => ![1,2,3,4,5,8]
  | 0,33 => ![1,2,3,4,5,8]
  | 0,40 => ![0,1,2,3,8,6]
  | 0,41 => ![1,7,6,8,5,4]
  | 0,48 => ![0,1,2,3,4,8]
  | 0,49 => ![1,2,3,4,8,6]
  | 0,56 => ![0,1,2,3,8,6]
  | 0,57 => ![2,1,7,6,8,4]
  | 1,1 => ![2,3,4,5,0,8]
  | 1,8 => ![0,1,2,3,8,6]
  | 1,16 => ![0,1,2,3,4,8]
  | 1,17 => ![1,2,3,4,8,6]
  | 1,24 => ![0,1,2,3,8,6]
  | 1,25 => ![1,2,7,6,8,4]
  | 1,32 => ![1,2,3,4,5,8]
  | 1,33 => ![1,2,3,4,5,8]
  | 1,40 => ![0,1,2,3,8,6]
  | 1,41 => ![1,2,7,6,8,5]
  | 1,48 => ![0,1,2,3,4,8]
  | 1,49 => ![1,2,3,4,8,6]
  | 1,56 => ![0,1,2,3,8,6]
  | 1,57 => ![1,2,7,6,8,4]
  | 2,1 => ![2,3,4,5,0,8]
  | 2,4 => ![0,5,4,3,2,8]
  | 2,5 => ![3,4,5,0,8,6]
  | 2,8 => ![0,1,2,3,8,6]
  | 2,12 => ![0,5,4,3,8,6]
  | 2,32 => ![1,2,3,4,5,8]
  | 2,33 => ![1,2,3,4,5,8]
  | 2,36 => ![1,7,3,4,5,8]
  | 2,37 => ![1,7,3,4,5,8]
  | 2,40 => ![0,1,2,3,8,6]
  | 2,41 => ![1,7,6,8,5,4]
  | 2,44 => ![1,7,6,8,5,4]
  | 2,45 => ![1,7,6,8,5,4]
  | _,_ => ![0,1,2,3,4,5]

set_option maxHeartbeats 3000000 in
theorem finite_steps : ∀ (w : Fin 3) (q : Fin 64), q.val≠0 →
    q.val.testBit (leftSite w).val=false → q.val.testBit (rightSite w).val=false →
    q.val=9 ∨ (w=2 ∧ q.val=13) ∨
    ∀ i j : Fin 6, (edge (first w) q.val ((witness w q i).val) ((witness w q j).val)=true ↔
      (SimpleGraph.pathGraph 6).Adj i j) := by
  simp only [SimpleGraph.pathGraph_adj]
  decide +kernel

theorem realizes {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) {r p q : V} {P Q : Nat}
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (ps : sign f p P) (qs : sign f q Q)
    (rp : G.Adj r p) (rq : G.Adj r q) (pq : ¬G.Adj p q) (i j : Fin 9) :
    G.Adj (mark f r p q i) (mark f r p q j) ↔ edge P Q i.val j.val=true := by
  fin_cases i <;> fin_cases j
  · exact iff_of_false (G.loopless.irrefl _) (by change ¬false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 0 1 ↔ true=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 0 2 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 0 3 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 0 4 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 0 5 ↔ true=true; decide)
  · exact iff_of_false (fun a => (far 0).2 a.symm) (by change ¬false=true; decide)
  · exact (G.adj_comm _ _).trans (ps 0)
  · exact (G.adj_comm _ _).trans (qs 0)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 1 0 ↔ true=true; decide)
  · exact iff_of_false (G.loopless.irrefl _) (by change ¬false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 1 2 ↔ true=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 1 3 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 1 4 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 1 5 ↔ false=true; decide)
  · exact iff_of_false (fun a => (far 1).2 a.symm) (by change ¬false=true; decide)
  · exact (G.adj_comm _ _).trans (ps 1)
  · exact (G.adj_comm _ _).trans (qs 1)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 2 0 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 2 1 ↔ true=true; decide)
  · exact iff_of_false (G.loopless.irrefl _) (by change ¬false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 2 3 ↔ true=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 2 4 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 2 5 ↔ false=true; decide)
  · exact iff_of_false (fun a => (far 2).2 a.symm) (by change ¬false=true; decide)
  · exact (G.adj_comm _ _).trans (ps 2)
  · exact (G.adj_comm _ _).trans (qs 2)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 3 0 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 3 1 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 3 2 ↔ true=true; decide)
  · exact iff_of_false (G.loopless.irrefl _) (by change ¬false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 3 4 ↔ true=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 3 5 ↔ false=true; decide)
  · exact iff_of_false (fun a => (far 3).2 a.symm) (by change ¬false=true; decide)
  · exact (G.adj_comm _ _).trans (ps 3)
  · exact (G.adj_comm _ _).trans (qs 3)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 4 0 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 4 1 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 4 2 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 4 3 ↔ true=true; decide)
  · exact iff_of_false (G.loopless.irrefl _) (by change ¬false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 4 5 ↔ true=true; decide)
  · exact iff_of_false (fun a => (far 4).2 a.symm) (by change ¬false=true; decide)
  · exact (G.adj_comm _ _).trans (ps 4)
  · exact (G.adj_comm _ _).trans (qs 4)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 5 0 ↔ true=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 5 1 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 5 2 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 5 3 ↔ false=true; decide)
  · exact f.map_rel_iff.trans (by change (SimpleGraph.cycleGraph 6).Adj 5 4 ↔ true=true; decide)
  · exact iff_of_false (G.loopless.irrefl _) (by change ¬false=true; decide)
  · exact iff_of_false (fun a => (far 5).2 a.symm) (by change ¬false=true; decide)
  · exact (G.adj_comm _ _).trans (ps 5)
  · exact (G.adj_comm _ _).trans (qs 5)
  · exact iff_of_false (far 0).2 (by change ¬false=true; decide)
  · exact iff_of_false (far 1).2 (by change ¬false=true; decide)
  · exact iff_of_false (far 2).2 (by change ¬false=true; decide)
  · exact iff_of_false (far 3).2 (by change ¬false=true; decide)
  · exact iff_of_false (far 4).2 (by change ¬false=true; decide)
  · exact iff_of_false (far 5).2 (by change ¬false=true; decide)
  · exact iff_of_false (G.loopless.irrefl _) (by change ¬false=true; decide)
  · exact iff_of_true rp rfl
  · exact iff_of_true rq rfl
  · exact (ps 0)
  · exact (ps 1)
  · exact (ps 2)
  · exact (ps 3)
  · exact (ps 4)
  · exact (ps 5)
  · exact iff_of_true rp.symm rfl
  · exact iff_of_false (G.loopless.irrefl _) (by change ¬false=true; decide)
  · exact iff_of_false pq (by change ¬false=true; decide)
  · exact (qs 0)
  · exact (qs 1)
  · exact (qs 2)
  · exact (qs 3)
  · exact (qs 4)
  · exact (qs 5)
  · exact iff_of_true rq.symm rfl
  · exact iff_of_false (fun a => pq a.symm) (by change ¬false=true; decide)
  · exact iff_of_false (G.loopless.irrefl _) (by change ¬false=true; decide)


theorem next_shape {V : Type*} {G : SimpleGraph V} (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G) {r p q : V}
    (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (w : Fin 3) (ps : sign f p (first w))
    (rp : G.Adj r p) (rq : G.Adj r q) (pq : ¬G.Adj p q) (hit : ∃ i, G.Adj q (f i))
    (m1 : ¬G.Adj q (f (leftSite w))) (m2 : ¬G.Adj q (f (rightSite w))) :
    sign f q 9 ∨ (w=2 ∧ sign f q 13) := by
  let Q := number f q
  have qs : sign f q Q.val := numbered f q
  have nz : Q.val≠0 := by
    intro e
    obtain ⟨j,hj⟩:=hit
    have g:=(qs j).mp hj
    simp [e] at g
  have miss (i : Fin 6) (h : ¬G.Adj q (f i)) : Q.val.testBit i.val=false :=
    Bool.eq_false_iff.mpr (fun e => h ((qs i).mpr e))
  rcases finite_steps w Q nz (miss _ m1) (miss _ m2) with same|⟨ww,same⟩|bad
  · exact Or.inl (same ▸ qs)
  · exact Or.inr ⟨ww,same ▸ qs⟩
  · exact False.elim (Op606Pure.forbid G hp (fun i => mark f r p q (witness w Q i)) (fun i j =>
      (realizes f far ps qs rp rq pq _ _).trans (bad i j)))

def rotation : Fin 3 → Fin 6 := ![3,3,2]
def target {V : Type*} {G : SimpleGraph V} (f : SimpleGraph.cycleGraph 6 ↪g G) (p : V) :
    Fin 3 → Fin 3 → V := ![![f 1,p,f 2],![f 1,f 2,p],![f 4,f 1,p]]

theorem force_step {V : Type*} {G : SimpleGraph V} (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) (w : Fin 3) (p : V)
    (rp : G.Adj r p) (ps : sign f p (first w)) : ∃ q, G.Adj r q ∧ (sign f q 9 ∨ (w=2 ∧ sign f q 13)) := by
  classical
  let C:=Op606Rotation.block (Op606Rotation.turn f (rotation w))
  let D:=target f p w
  have leg (i : Fin 3) : D i=C i ∨ G.Adj (C i) (D i) := by
    fin_cases w <;> fin_cases i
    · right; exact f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
    · right; exact ((ps 1).mpr (by decide)).symm
    · left; rfl
    · right; exact f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
    · right; exact f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 1 2)
    · right; exact ((ps 2).mpr (by decide)).symm
    · right; exact f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 5 4)
    · right; exact f.map_rel_iff.mpr (by decide : (SimpleGraph.cycleGraph 6).Adj 0 1)
    · right; exact ((ps 1).mpr (by decide)).symm
  have esc : ∃ q, (q=r ∨ G.Adj r q) ∧ ¬CopsCanWinFrom G 3 D q := by
    by_contra! h
    exact (Op606GateCount.turn_loses G (by decide) hp f r far single lose (rotation w)) (.step C r D leg h)
  obtain ⟨q,mv,lost⟩:=esc
  have safe (i : Fin 3) : ¬G.Adj (D i) q := fun e => lost (Op606Rotation.covered_win ⟨i,Or.inr e⟩)
  have pos : (∃ i, D i=p) ∧ (∃ i, D i=f (leftSite w)) ∧ (∃ i, D i=f (rightSite w)) := by
    fin_cases w
    · exact ⟨⟨1,rfl⟩,⟨0,rfl⟩,⟨2,rfl⟩⟩
    · exact ⟨⟨2,rfl⟩,⟨0,rfl⟩,⟨1,rfl⟩⟩
    · exact ⟨⟨2,rfl⟩,⟨1,rfl⟩,⟨0,rfl⟩⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩:=pos
  have pq : ¬G.Adj p q := ha ▸ safe a
  have rq:=mv.resolve_left (fun e => pq (e ▸ rp.symm))
  refine ⟨q,rq,next_shape hp f far w ps rp rq pq (single q rq) ?_ ?_⟩
  · exact fun e => safe b (hb ▸ e.symm)
  · exact fun e => safe c (hc ▸ e.symm)

theorem pure_zero {V : Type*} {G : SimpleGraph V} (hc : G.Connected) (hp : IsPkFree G 6)
    (f : SimpleGraph.cycleGraph 6 ↪g G) (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i))
    (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) :
    ∃ p, G.Adj r p ∧ sign f p 9 := by
  obtain ⟨p,_,tight,_,_,_⟩:=Op606GateCount.two G hc (by decide) hp f r far single lose 0
  let P:=number f p
  have ps : sign f p P.val := numbered f p
  have bound : ∀ n : Fin 64, n.val.testBit 0=true → n.val.testBit 3=true →
      (∀ j : Fin 6, n.val.testBit j.val=true → j.val≤3) → n.val=9 ∨ n.val=11 ∨ n.val=13 ∨ n.val=15 := by decide
  have get := bound P ((ps 0).mp tight.2.1) ((ps 3).mp tight.2.2.1) (fun j h =>
    tight.2.2.2 j (by simpa using (ps j).mpr h))
  have short (w : Fin 3) (hw : w≠2) (z : _) (rz : G.Adj r z) (sz : sign f z (first w)) :
      ∃ q, G.Adj r q ∧ sign f q 9 := by
    obtain ⟨q,rq,h|⟨e,_⟩⟩:=force_step hp f r far single lose w z rz sz
    · exact ⟨q,rq,h⟩
    · exact (hw e).elim
  rcases get with e|e|e|e
  · exact ⟨p,tight.1,e ▸ ps⟩
  · exact short 0 (by decide) p tight.1 (by change sign f p 11; simpa only [e] using ps)
  · exact short 1 (by decide) p tight.1 (by change sign f p 13; simpa only [e] using ps)
  · obtain ⟨q,rq,h|⟨_,h⟩⟩:=force_step hp f r far single lose 2 p tight.1 (by change sign f p 15; simpa only [e] using ps)
    · exact ⟨q,rq,h⟩
    · exact short 1 (by decide) q rq h

end Op606Force

theorem pk_free_six_hole_singleton_loss_requires_every_antipodal_exit {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) (hp : IsPkFree G 6) (f : SimpleGraph.cycleGraph 6 ↪g G)
    (r : V) (far : ∀ i, r≠f i ∧ ¬G.Adj r (f i)) (single : ∀ z, G.Adj r z → ∃ i, G.Adj z (f i))
    (lose : ¬CopsCanWinFrom G 3 (Op606Rotation.block f) r) (a : Fin 3) :
    ∃ p, G.Adj r p ∧ Op606Pure.signature f a p := by
  let s:=Op606Pure.base a
  let g:=Op606Rotation.turn f s
  have far' (i : Fin 6) : r≠g i ∧ ¬G.Adj r (g i) := far (i+s)
  have single' z (e : G.Adj r z) : ∃ j, G.Adj z (g j) := by
    obtain ⟨j,h⟩:=single z e
    refine ⟨j-s,?_⟩
    change G.Adj z (f (j-s+s)); simpa using h
  obtain ⟨p,rp,sig⟩:=Op606Force.pure_zero hc hp g r far' single'
    (Op606GateCount.turn_loses G (by decide) hp f r far single lose s)
  refine ⟨p,rp,fun i => ?_⟩
  have h:=sig (i-s)
  have ar : ∀ (a : Fin 3) (i : Fin 6), (9:Nat).testBit (i-Op606Pure.base a).val=true ↔ Op606Pure.grp i=a := by decide
  change G.Adj p (f (i-s+s)) ↔ _ at h
  simpa only [sub_add_cancel] using h.trans (ar a i)
