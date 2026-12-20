import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeMiddleHoleLossRequiresNearTriple
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic
import AFTD.Kb.Tcs.PkFreeHoleDominatedFarRegionOfLengthEightToTen
import AFTD.Kb.Tcs.PkFreeHoleDominatedRegionLossRequiresPureThreeStepGate
import AFTD.Kb.Tcs.PkFreeHoleDominatedRegionLossExitOnAnyFourSites
import AFTD.Kb.Tcs.PkFreeHoleMaximumGapGuardHandoff
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Bit

/-!
# pk_free_hole_dominated_far_region_of_length_at_least_eight

Topic: graphs   Node: 070c70970166

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Generalized guarded path insertion and the pursuit in experiment 70359 (earlier version 69390).

In a connected graph with no induced path on k vertices, k at least eight, let R be a connected region disjoint and anticomplete to an induced k-cycle, with all its boundary vertices adjacent to the cycle. If one vertex in the graph dominates R, then k minus three cops initially occupying sites 3 through k minus one of the cycle can capture any robber starting in R.
-/

namespace Op606Guard
open Op606Tableau (Mem put)
open Op606StretchedPath (consecutive forbid)
open Op606Long (cycle_adjacency cyclic)
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {V : Type*} {G : SimpleGraph V} {b t s n : Nat}
  {f : SimpleGraph.cycleGraph (b+t) ↪g G} {x : Nat → V} {m : Mem}

abbrev endSite (b s : Nat) := if s+1=b then 0 else s+1
abbrev seam (b s i j : Nat) := (i=s ∧ j=endSite b s) ∨ (j=s ∧ i=endSite b s)
def place {b : Nat} (t s : Nat) (i : Fin b) : Fin (b+t) :=
  ⟨if i.val ≤ s then i.val else i.val+t,by have:=i.isLt; split <;> omega⟩

def fill (f : SimpleGraph.cycleGraph (b+t) ↪g G) (s : Nat) (hs : s<b) (j : Fin t) : V :=
  f ⟨s+1+j.val,by have:=j.isLt; omega⟩

structure View (s : Nat) (f : SimpleGraph.cycleGraph (b+t) ↪g G) (x : Nat → V) (n : Nat) (m : Mem) : Prop where
  size : 6 ≤ b
  cut : s<b
  large : b ≤ n
  base : ∀ i (hi : i<b), x i=f (place t s ⟨i,hi⟩)
  clearTail : ∀ i, b  ≤  i → i<n → ∀ j, ¬G.Adj (x i) (fill f s cut j)
  graph : ∀ i j z, m i j=some z → i<n ∧ j<n ∧ (G.Adj (x i) (x j) ↔ z=true ∧ (t=0 ∨ ¬seam b s i j))

theorem View.set (h : View s f x n m) {i j z} (hi : i<n) (hj : j<n) (fresh : b ≤ i)
    (e : G.Adj (x i) (x j) ↔ z=true) : View s f x n (put m i j z) := by
  refine ⟨h.size,h.cut,h.large,h.base,h.clearTail,?_⟩
  have hs:=h.cut
  intro u v w get
  unfold put at get
  split at get
  next alt =>
    cases Option.some.inj get
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨hi,hj,e.trans (iff_self_and.mpr ?_)⟩
      intro _
      exact .inr (by dsimp [seam,endSite]; split_ifs <;> omega)
    · refine ⟨hj,hi,(G.adj_comm _ _).trans (e.trans (iff_self_and.mpr ?_))⟩
      intro _
      exact .inr (by dsimp [seam,endSite]; split_ifs <;> omega)
  next => exact h.graph _ _ _ get

theorem View.extend (h : View s f x n m) {y : V} (hy : ∀ j, ¬G.Adj y (fill f s h.cut j)) :
    View s f (Function.update x n y) (n+1) m := by
  have hn:=h.large
  refine ⟨h.size,h.cut,by omega,?_,?_,?_⟩
  · intro i hi
    rw [Function.update_of_ne (show i≠n by omega),h.base i hi]
  · intro i hi hi' j
    by_cases e : i=n
    · subst i; simpa using hy j
    · rw [Function.update_of_ne e]
      exact h.clearTail i hi (by omega) j
  · intro i j z e
    obtain ⟨hi,hj,r⟩:=h.graph i j z e
    rw [Function.update_of_ne (ne_of_lt hi),Function.update_of_ne (ne_of_lt hj)]
    exact ⟨by omega,by omega,r⟩

theorem View.cross (h : View s f x n m) (i : Nat) (hi : i<n) (j : Fin t) :
    G.Adj (x i) (fill f s h.cut j) ↔ (i=s ∧ j.val=0) ∨ (i=endSite b s ∧ j.val+1=t) := by
  have hs:=h.cut
  have hb:=h.size
  have:=j.isLt
  by_cases small : i<b
  · rw [h.base _ small,fill,f.map_rel_iff,cycle_adjacency (by omega)]
    dsimp [cyclic,place,endSite]
    split_ifs <;> omega
  · exact iff_of_false (h.clearTail i (by omega) hi j) (by dsimp [endSite]; split_ifs <;> omega)

def initial (b : Nat) : Mem := fun i j =>
  if i<b ∧ j<b then some (decide (cyclic b i j)) else none

def sites (s : Nat) (f : SimpleGraph.cycleGraph (b+t) ↪g G) (hb : 6 ≤ b) (i : Nat) : V :=
  f (place t s ⟨if i<b then i else 0,by split <;> omega⟩)

theorem start (s : Nat) (f : SimpleGraph.cycleGraph (b+t) ↪g G) (hb : 6 ≤ b) (hs : s<b) :
    View s f (sites s f hb) b (initial b) := by
  have base (i : Nat) (hi : i<b) : sites s f hb i=f (place t s ⟨i,hi⟩) := by simp [sites,hi]
  refine ⟨hb,hs,le_rfl,base,fun i a u => by omega,?_⟩
  intro i j z e
  unfold initial at e
  split at e
  next bounds =>
    cases Option.some.inj e
    refine ⟨bounds.1,bounds.2,?_⟩
    rw [base i bounds.1,base j bounds.2,f.map_rel_iff,cycle_adjacency (by omega),decide_eq_true_eq]
    dsimp [cyclic,place,seam,endSite]
    split_ifs <;> omega
  next => contradiction

theorem View.impossible (h : View s f x n m) (hp : IsPkFree G (b+t))
    (w : Fin b → Nat) (c : Nat) (rev : Bool) (hc : c<b)
    (bounds : ∀ i, w i<n)
    (pattern : ∀ i j, i≠j → m (w i) (w j) = some (decide (i.val+1=j.val ∨ j.val+1=i.val)))
    (pos : ∀ i, (w i=(if rev then endSite b s else s) ↔ i.val=c) ∧
      (w i=(if rev then s else endSite b s) ↔ i.val=c+1)) : False := by
  let F (j : Fin t) := fill f s h.cut (if rev then j.rev else j)
  have hb:=h.size
  apply Op606Relay.insert (by omega) hp c hc (fun i => x (w i)) F
  · intro i j
    by_cases e : i=j
    · subst j
      simp [consecutive]
    rw [(h.graph _ _ _ (pattern i j e)).2.2,decide_eq_true_eq]
    cases rev
    · simp only [Bool.false_eq_true,↓reduceIte] at pos
      simp only [seam,(pos i).1,(pos i).2,(pos j).1,(pos j).2,consecutive]
      tauto
    · simp only [↓reduceIte] at pos
      simp only [seam,(pos i).1,(pos i).2,(pos j).1,(pos j).2,consecutive]
      tauto
  · intro i j
    have := i.isLt
    have := j.isLt
    unfold F fill
    rw [f.map_rel_iff,cycle_adjacency (by omega)]
    cases rev <;> simp only [Bool.false_eq_true,↓reduceIte,Fin.val_rev,cyclic,consecutive] <;> omega
  · intro i j
    have := j.isLt
    unfold F
    rw [h.cross _ (bounds i)]
    cases rev
    · simp only [Bool.false_eq_true,↓reduceIte] at pos
      simp only [Bool.false_eq_true,↓reduceIte,(pos i).1,(pos i).2]
    · simp only [↓reduceIte] at pos
      simp only [↓reduceIte,(pos i).1,(pos i).2,Fin.val_rev]
      omega

abbrev Team (b : Nat) := Fin (b-3) → Nat
def roster (x : Nat → V) (F : Fin t → V) (p : Team b) (i : Fin (b+t-3)) : V :=
  if h : i.val<b-3 then x (p ⟨i.val,h⟩)
  else if he : i.val-(b-3)<t then F ⟨i.val-(b-3),he⟩ else x 0

def slot (t : Nat) (i : Fin (b-3)) : Fin (b+t-3) :=
  ⟨i.val,by have:=i.isLt;omega⟩
def extra (b : Nat) (hb : 6≤b) (j : Fin t) : Fin (b+t-3) :=
  ⟨b-3+j.val,by have:=j.isLt;omega⟩

theorem named (x : Nat → V) (F : Fin t → V) (p : Team b) (i : Fin (b-3)) :
    roster x F p (slot (b:=b) t i)=x (p i) := by simp [roster,slot,i.isLt]
theorem guard (x : Nat → V) (F : Fin t → V) (p : Team b) (hb : 6≤b) (j : Fin t) :
    roster x F p (extra b hb j)=F j := by
  have := j.isLt
  simp [roster,extra,show ¬ b-3+j.val<b-3 by omega]

theorem parts (hb : 6≤b) (i : Fin (b+t-3)) :
    (∃ j : Fin (b-3), slot (b:=b) t j=i) ∨ (∃ j : Fin t, extra b hb j=i) := by
  have:=i.isLt
  by_cases e : i.val<b-3
  · exact .inl ⟨⟨i.val,e⟩,rfl⟩
  · exact .inr ⟨⟨i.val-(b-3),by omega⟩,Fin.ext (by dsimp [extra]; omega)⟩

def push (hb : 6≤b) (a : Fin (b-3)) (i : Fin (b+t-3)) : Fin (b+t-3) :=
  ⟨if i.val=a.val then (if t=0 then a.val else b-3)
    else if i.val<b-3 then i.val else if i.val+1=b+t-3 then a.val else i.val+1,
    by have:=a.isLt; have:=i.isLt; split_ifs <;> omega⟩

noncomputable def shift (t : Nat) (hb : 6≤b) (a : Fin (b-3)) : Equiv.Perm (Fin (b+t-3)) :=
  Equiv.ofBijective (push hb a) (Function.Injective.bijective_of_finite (by
    intro i j e
    have:=i.isLt
    have:=j.isLt
    have:=a.isLt
    have ev:=congrArg Fin.val e
    apply Fin.ext
    dsimp [push] at ev
    split_ifs at ev <;> omega))

abbrev step (G : SimpleGraph V) (u v : V) := v=u ∨ G.Adj u v
theorem step.flip {u v : V} (h : step G u v) : step G v u :=
  h.imp Eq.symm SimpleGraph.Adj.symm

theorem View.relay (h : View s f x n m) (p q : Team b) (a : Fin (b-3))
    (pa : p a=s) (qa : q a=endSite b s)
    (each : ∀ i, i≠a → step G (x (p i)) (x (q i))) (i : Fin (b+t-3)) :
    step G (roster x (fill f s h.cut) p i) (roster x (fill f s h.cut) q (shift t h.size a i)) := by
  have hb:=h.size
  have hs:=h.cut
  have al:=a.isLt
  have right : endSite b s<b := by unfold endSite; split <;> omega
  rcases parts hb i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [named]
    by_cases e : j=a
    · subst j
      rw [pa,h.base _ hs]
      right
      by_cases z : t=0
      · have key : shift t hb a (slot (b:=b) t a)=slot (b:=b) t a := by
          apply Fin.ext
          change (push hb a _).val=_
          simp [push,slot,z]
        rw [key,named,qa,h.base _ right,f.map_rel_iff,cycle_adjacency (by omega)]
        dsimp [cyclic,place,endSite]
        split_ifs <;> omega
      · have key : shift t hb a (slot (b:=b) t a)=extra b hb (⟨0,by omega⟩ : Fin t) := by
          apply Fin.ext
          change (push hb a _).val=_
          simp [push,slot,extra,z]
        rw [key,guard,fill,f.map_rel_iff,cycle_adjacency (by omega)]
        dsimp [cyclic,place]; split <;> omega
    · have key : shift t hb a (slot (b:=b) t j)=slot (b:=b) t j := by
        apply Fin.ext
        change (push hb a _).val=_
        simp [push,slot,show j.val≠a.val from fun eq => e (Fin.ext eq),j.isLt]
      rw [key,named]
      exact each j e
  · rw [guard]
    have jl:=j.isLt
    right
    by_cases last : j.val+1=t
    · have key : shift t hb a (extra b hb j)=slot (b:=b) t a := by
        apply Fin.ext
        change (push hb a _).val=_
        dsimp [push,extra,slot]
        split_ifs <;> omega
      rw [key,named,qa,h.base _ right,fill,f.map_rel_iff,cycle_adjacency (by omega)]
      dsimp [cyclic,place,endSite]
      split_ifs <;> omega
    · have key : shift t hb a (extra b hb j)=extra b hb (⟨j.val+1,by omega⟩ : Fin t) := by
        apply Fin.ext
        change (push hb a _).val=_
        dsimp [push,extra]
        split_ifs <;> omega
      rw [key,guard,fill,fill,f.map_rel_iff,cycle_adjacency (by omega)]
      dsimp [cyclic]; omega
end Op606Guard

namespace Op606Guard
open Op606Tableau (Mem put)
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
variable {V : Type*} {G : SimpleGraph V} {b t s n : Nat}
  {f : SimpleGraph.cycleGraph (b+t) ↪g G} {x : Nat → V} {m : Mem}

abbrev direct (b s : Nat) (m : Mem) (i j : Nat) :=
  i=j ∨ (m i j=some true ∧ ¬seam b s i j)

theorem View.go (h : View s f x n m) {i j} (ok : direct b s m i j) :
    step G (x i) (x j) := by
  rcases ok with eq|⟨e,nc⟩
  · exact .inl (congrArg x eq.symm)
  · exact .inr ((h.graph _ _ _ e).2.2.mpr ⟨rfl,.inr nc⟩)

abbrev legal (b s : Nat) (m : Mem) (p q : Team b) (a : Nat) :=
  ∀ i : Fin (b-3), if i.val=a then (m (p i) (q i)=some true ∧ seam b s (p i) (q i))
       else direct b s m (p i) (q i)

theorem View.deck (h : View s f x n m) (p q : Team b) (a : Nat) (ok : legal b s m p q a) :
    ∃ e : Equiv.Perm (Fin (b+t-3)), ∀ i,
      step G (roster x (fill f s h.cut) p i) (roster x (fill f s h.cut) q (e i)) := by
  by_cases small : a < b-3
  · let j : Fin (b-3) := ⟨a,small⟩
    have hj : j.val=a := rfl
    have go (i : Fin (b-3)) (e : i≠j) : step G (x (p i)) (x (q i)) :=
      h.go (by simpa only [if_neg (show i.val≠a from fun eq => e (Fin.ext eq))] using ok i)
    have oj:=ok j
    rw [if_pos hj] at oj
    rcases oj.2 with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨_,h.relay p q j u v go⟩
    · refine ⟨(shift t h.size j).symm,fun i => ?_⟩
      have e:=h.relay q p j u v (fun i e => (go i e).flip) ((shift t h.size j).symm i)
      rw [Equiv.apply_symm_apply] at e
      exact e.flip
  · refine ⟨Equiv.refl _,fun i => ?_⟩
    change step G _ (roster x _ q i)
    rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [named,named]
      exact h.go (by simpa only [if_neg (show j.val≠a by have:=j.isLt;omega)] using ok j)
    · rw [guard,guard]
      exact .inl rfl

def after (b : Nat) (m : Mem) (n r : Nat) (q : Team b) : Mem :=
  fun i j =>
    if (i=n ∧ j=r) ∨ (i=r ∧ j=n) then some true
    else if (i=n ∧ ∃ a, q a=j) ∨ (j=n ∧ ∃ a, q a=i) then some false
    else m i j

theorem View.after_move (h : View s f x n m) {r} (hr : r<n) (q : Team b)
    (bd : ∀ i, q i<n) {y : V} (near : G.Adj (x r) y)
    (miss : ∀ i, ¬ G.Adj (x (q i)) y) (tail : ∀ j, ¬G.Adj y (fill f s h.cut j)) :
    View s f (Function.update x n y) (n+1) (after b m n r q) := by
  have hu:=h.extend tail
  have same (i : Nat) (hi : i<n) : Function.update x n y i=x i := Function.update_of_ne (ne_of_lt hi) ..
  have good := hu.set (i:=n) (j:=r) (z:=true) (by omega) (by omega) h.large
    (by simp [same r hr,near.symm])
  have extra' (a) := hu.set (i:=n) (j:=q a) (z:=false) (by omega) (by have:=bd a; omega) h.large
    (by simp [same _ (bd a),G.adj_comm y (x (q a)),miss a])
  refine ⟨hu.size,hu.cut,hu.large,hu.base,hu.clearTail,?_⟩
  intro i j z e
  unfold after at e
  split at e
  next alt => exact good.graph _ _ _ (by unfold put; rw [if_pos alt]; exact e)
  split at e
  next alt =>
    rcases alt with ⟨rfl,a,rfl⟩|⟨rfl,a,rfl⟩ <;>
      exact (extra' a).graph _ _ _ (by unfold put; simp only [true_or,or_true, and_self,↓reduceIte];exact e)
  next => exact hu.graph _ _ _ e

def Loss (s : Nat) (f : SimpleGraph.cycleGraph (b+t) ↪g G) (hs : s<b) (x : Nat → V) (p : Team b) (r : Nat) :=
  ¬ CopsCanWinFrom G (b+t-3) (roster x (fill f s hs) p) (x r)

abbrev hit (b s : Nat) (m : Mem) (q : Team b) (r : Nat) :=
  ∃ i, m (q i) r=some true ∧ ¬seam b s (q i) r

theorem View.advance (h : View s f x n m) {p r} (lose : Loss s f h.cut x p r)
    (q : Team b) (a : Nat) (hr : r<n) (bd : ∀ i, q i<n)
    (ok : legal b s m p q a) (touch : hit b s m q r) :
    ∃ y, let x' := Function.update x n y
         View s f x' (n+1) (after b m n r q) ∧ Loss s f h.cut x' q n := by
  let F:=fill f s h.cut
  obtain ⟨e,leg⟩:=h.deck p q a ok
  have ex : ∃ y, (y=x r ∨ G.Adj (x r) y) ∧ ¬ CopsCanWinFrom G (b+t-3) (roster x F q) y := by
    by_contra! no
    exact lose (.step _ _ (fun i => roster x F q (e i)) leg
      (fun y hy => Op606Triangle.reindex e (no y hy)))
  obtain ⟨y,mv,lost⟩:=ex
  have safe (i) : ¬G.Adj (roster x F q i) y :=
    fun v => lost (Op606Rotation.covered_win ⟨i,.inr v⟩)
  have miss (j) : ¬G.Adj (x (q j)) y := by
    rw [←named x F q j]
    exact safe _
  have tail (j) : ¬G.Adj y (F j) := by
    rw [←guard x F q h.size j]
    exact fun v => safe _ v.symm
  obtain ⟨u,v,nc⟩:=touch
  have xy:=mv.resolve_left (fun eq => miss u (eq.symm ▸ (h.graph _ _ _ v).2.2.mpr ⟨rfl,.inr nc⟩))
  refine ⟨y,h.after_move hr q bd xy miss tail,?_⟩
  have eq : roster (Function.update x n y) F q=roster x F q := by
    funext i
    rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [named,named,Function.update_of_ne (ne_of_lt (bd j))]
    · rw [guard, guard]
  change ¬CopsCanWinFrom G _ (roster (Function.update x n y) F q) (Function.update x n y n)
  rwa [eq, Function.update_self]
end Op606Guard

namespace Op606Guard
open Op606Tableau (Mem put)
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

inductive Cert (b : Nat) where
  | path (w : Fin b → Nat) (c : Nat) (rev : Bool)
  | branch (i j : Nat) (yes no : Cert b)
  | next (q : Team b) (a : Nat) (child : Cert b)

variable {V : Type*} {G : SimpleGraph V} {b t s n : Nat}
  {f : SimpleGraph.cycleGraph (b+t) ↪g G} {x : Nat → V} {m : Mem}

def check (s : Nat) (tree : Cert b) (m : Mem) (n : Nat) (p : Team b) (r : Nat) : Bool :=
  match tree with
  | .path w c rev =>
    decide (c<b ∧ (∀ i, w i<n) ∧
      (∀ i j, i≠j → m (w i) (w j) = some (decide (i.val+1=j.val ∨ j.val+1=i.val))) ∧
      ∀ i, (w i=(if rev then endSite b s else s) ↔ i.val=c) ∧
        (w i=(if rev then s else endSite b s) ↔ i.val=c+1))
  | .branch i j y z => decide (b ≤ i ∧ i<n ∧ j<n) &&
      check s y (put m i j true) n p r && check s z (put m i j false) n p r
  | .next q a child =>
    decide (r<n ∧ (∀ i, q i<n) ∧ legal b s m p q a ∧ hit b s m q r) &&
    check s child (after b m n r q) (n+1) q n

theorem sound (tree : Cert b) {p r} (hp : IsPkFree G (b+t)) (h : View s f x n m)
    (lose : Loss s f h.cut x p r) (ok : check s tree m n p r=true) : False := by
  induction tree generalizing x n m p r with
  | path w c rev =>
    rw [check,decide_eq_true_eq] at ok
    exact h.impossible hp w c rev ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  | branch i j y z iy iz =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hi,u,v⟩,hy⟩,hz⟩:=ok
    by_cases e : G.Adj (x i) (x j)
    · exact iy (h.set u v hi (by simp [e])) lose hy
    · exact iz (h.set u v hi (by simp [e])) lose hz
  | next q a child ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hr,bd,go,ht⟩,sub⟩:=ok
    obtain ⟨y,h',l⟩:=h.advance lose q a hr bd go ht
    exact ih h' l sub

end Op606Guard

namespace Op606Guard
open Op606Tableau (Mem)
variable {V : Type*} {G : SimpleGraph V} {b t s n : Nat}
  {f : SimpleGraph.cycleGraph (b+t) ↪g G} {x : Nat → V} {m : Mem}

def mark (m : Mem) (n a : Nat) : Mem := fun i j =>
  if i=n ∧ j<n then some (a.testBit j)
  else if j=n ∧ i<n then some (a.testBit i) else m i j

theorem View.marked (h : View s f x n m) {y : V} (a : Nat)
    (tail : ∀ j, ¬G.Adj y (fill f s h.cut j))
    (near : ∀ i : Fin n, G.Adj y (x i.val) ↔ a.testBit i.val=true) :
    View s f (Function.update x n y) (n+1) (mark m n a) := by
  have hu:=h.extend tail
  have good (i : Nat) (hi : i<n) :=
    hu.set (i:=n) (j:=i) (z:=a.testBit i) (by omega) (by omega) h.large
      (by rw [Function.update_self,Function.update_of_ne (ne_of_lt hi)]; exact near ⟨i,hi⟩)
  refine ⟨hu.size,hu.cut,hu.large,hu.base,hu.clearTail,?_⟩
  intro i j z e
  unfold mark at e
  split at e
  next alt =>
    obtain ⟨rfl,lt⟩:=alt
    exact (good _ lt).graph _ _ _ (by simpa [Op606Tableau.put] using e)
  split at e
  next alt =>
    obtain ⟨rfl,lt⟩:=alt
    exact (good _ lt).graph _ _ _ (by simpa [Op606Tableau.put] using e)
  next => exact hu.graph _ _ _ e

theorem rearrange {l : Nat} {C D : Fin l → V} {r : V}
    (inj : Function.Injective D) (cov : ∀ i, ∃ j, C j=D i)
    (win : CopsCanWinFrom G l D r) : CopsCanWinFrom G l C r := by
  choose a ha using cov
  have h : Function.Injective a := fun i j e =>
    inj ((ha i).symm.trans ((congrArg C e).trans (ha j)))
  let perm : Fin l ≃ Fin l := Equiv.ofBijective a h.bijective_of_finite
  have eq : D=fun i => C (perm i) := funext (fun i => (ha i).symm)
  rw [eq] at win
  simpa only [Equiv.apply_symm_apply] using Op606Triangle.reindex perm.symm win

theorem View.injective (h : View s f x n m) (p : Team b)
    (small : ∀ i, p i<b) (inj : Function.Injective p) :
    Function.Injective (roster x (fill f s h.cut) p) := by
  intro i j eq
  rcases parts h.size i with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
    rcases parts h.size j with ⟨v,rfl⟩|⟨v,rfl⟩
  · rw [named,named,h.base _ (small _),h.base _ (small _)] at eq
    have a:=congrArg Fin.val (f.injective eq)
    have r : p u=p v := by dsimp [place] at a; split_ifs at a <;> omega
    rw [inj r]
  · rw [named,guard,h.base _ (small _),fill] at eq
    have a:=congrArg Fin.val (f.injective eq)
    have:=v.isLt
    dsimp [place] at a; split_ifs at a <;> omega
  · rw [guard,named,h.base _ (small _),fill] at eq
    have a:=congrArg Fin.val (f.injective eq)
    have:=u.isLt
    dsimp [place] at a; split_ifs at a <;> omega
  · rw [guard,guard,fill,fill] at eq
    have a:=congrArg Fin.val (f.injective eq)
    have r : u.val=v.val := by dsimp at a;omega
    rw [Fin.ext r]
end Op606Guard

namespace Op606Guard.Gate
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
def startTeam : Team 10 := ![0,1,2,3,7,8,9]
def data := mark (mark (initial 10) 10 0) 11 1033
def sub0 : Cert 10 := (.branch 17 7 (.branch 17 2 (.path ![14, 11, 0, 1, 2, 17, 7, 6, 5, 4] 6 true) (.path ![2, 1, 0, 11, 16, 17, 7, 6, 5, 4] 6 true)) (.branch 17 8 (.path ![1, 0, 11, 16, 17, 8, 7, 6, 5, 4] 6 true) (.branch 17 9 (.path ![4, 5, 6, 7, 8, 9, 17, 16, 11, 14] 2 false) (.path ![4, 5, 6, 7, 8, 9, 0, 11, 16, 17] 2 false))))
def sub1 : Cert 10 := (.branch 16 7 (.path ![1, 0, 12, 4, 5, 6, 7, 16, 15, 14] 5 false) (.branch 16 8 (.path ![1, 0, 12, 4, 5, 6, 7, 8, 16, 15] 5 false) (.branch 16 2 (.path ![8, 7, 6, 5, 4, 12, 0, 1, 2, 16] 1 true) (.branch 16 11 (.branch 16 9 (.path ![12, 4, 5, 6, 7, 8, 9, 16, 11, 14] 3 false) (.next ![0, 11, 14, 1, 4, 6, 5] 10 sub0)) (.path ![8, 7, 6, 5, 4, 12, 0, 11, 15, 16] 1 true)))))
def sub2 : Cert 10 := (.branch 15 7 (.path ![2, 1, 0, 12, 10, 14, 15, 7, 6, 5] 7 true) (.branch 15 8 (.path ![2, 1, 0, 12, 10, 14, 15, 8, 7, 6] 8 true) (.branch 15 9 (.branch 15 4 (.branch 15 11 (.path ![2, 1, 0, 11, 15, 4, 5, 6, 7, 8] 7 false) (.path ![2, 1, 0, 11, 14, 15, 4, 5, 6, 7] 8 false)) (.branch 15 11 (.next ![12, 0, 14, 1, 5, 6, 4] 10 sub1) (.path ![11, 10, 12, 4, 5, 6, 7, 8, 9, 15] 5 false))) (.path ![5, 6, 7, 8, 9, 0, 12, 10, 14, 15] 1 false))))
def sub3 : Cert 10 := (.branch 14 8 (.path ![3, 2, 1, 0, 12, 13, 14, 8, 7, 6] 8 true) (.branch 14 5 (.path ![3, 2, 1, 0, 12, 13, 14, 5, 6, 7] 8 false) (.branch 14 4 (.branch 14 11 (.path ![2, 1, 0, 11, 14, 4, 5, 6, 7, 8] 7 false) (.path ![2, 1, 0, 11, 13, 14, 4, 5, 6, 7] 8 false)) (.branch 14 9 (.path ![7, 6, 5, 4, 3, 2, 1, 0, 9, 14] 0 true) (.branch 14 11 (.branch 14 10 (.next ![0, 1, 10, 2, 5, 6, 12] 5 sub2) (.path ![9, 8, 7, 6, 5, 4, 12, 10, 11, 14] 2 true)) (.path ![4, 5, 6, 7, 8, 9, 0, 11, 13, 14] 2 false))))))
def sub4 : Cert 10 := (.branch 17 7 (.path ![1, 2, 3, 4, 12, 13, 16, 17, 7, 6] 8 true) (.branch 17 8 (.path ![1, 2, 3, 4, 12, 13, 16, 17, 8, 7] 9 true) (.branch 17 9 (.path ![2, 3, 4, 12, 13, 16, 17, 9, 8, 7] 9 true) (.branch 17 5 (.branch 17 10 (.branch 17 11 (.path ![1, 2, 3, 11, 17, 5, 6, 7, 8, 9] 6 false) (.path ![1, 2, 3, 11, 10, 17, 5, 6, 7, 8] 7 false)) (.path ![9, 8, 7, 6, 5, 17, 16, 13, 12, 10] 2 true)) (.path ![9, 8, 7, 6, 5, 4, 12, 13, 16, 17] 2 true)))))
def sub5 : Cert 10 := (.branch 16 7 (.path ![2, 1, 0, 12, 10, 15, 16, 7, 6, 5] 7 true) (.branch 16 8 (.path ![2, 1, 0, 12, 10, 15, 16, 8, 7, 6] 8 true) (.branch 16 4 (.branch 16 11 (.path ![2, 1, 0, 11, 16, 4, 5, 6, 7, 8] 7 false) (.path ![2, 1, 0, 11, 10, 15, 16, 4, 5, 6] 9 false)) (.branch 16 11 (.path ![8, 7, 6, 5, 4, 12, 0, 11, 16, 15] 1 true) (.branch 16 9 (.path ![11, 10, 12, 4, 5, 6, 7, 8, 9, 16] 5 false) (.branch 16 3 (.path ![5, 6, 7, 8, 9, 0, 1, 2, 3, 16] 1 false) (.branch 16 13 (.next ![1, 2, 13, 3, 4, 6, 12] 10 sub4) (.path ![13, 12, 4, 5, 6, 7, 8, 9, 15, 16] 4 false))))))))
def sub6 : Cert 10 := (.branch 15 7 (.path ![2, 1, 0, 12, 13, 14, 15, 7, 6, 5] 7 true) (.branch 15 8 (.path ![2, 1, 0, 12, 13, 14, 15, 8, 7, 6] 8 true) (.branch 15 9 (.branch 15 10 (.branch 15 4 (.branch 15 11 (.path ![2, 1, 0, 11, 15, 4, 5, 6, 7, 8] 7 false) (.path ![2, 1, 0, 11, 10, 15, 4, 5, 6, 7] 8 false)) (.branch 15 11 (.path ![8, 7, 6, 5, 4, 12, 0, 11, 15, 14] 1 true) (.next ![0, 1, 12, 2, 5, 6, 10] 10 sub5))) (.path ![5, 6, 7, 8, 9, 15, 14, 13, 12, 10] 1 false)) (.path ![5, 6, 7, 8, 9, 0, 12, 13, 14, 15] 1 false))))
def sub7 : Cert 10 := (.branch 14 8 (.path ![3, 2, 1, 0, 12, 13, 14, 8, 7, 6] 8 true) (.branch 14 5 (.path ![3, 2, 1, 0, 12, 13, 14, 5, 6, 7] 8 false) (.branch 14 9 (.branch 14 11 (.path ![1, 2, 3, 11, 14, 9, 8, 7, 6, 5] 7 true) (.branch 14 10 (.path ![1, 2, 3, 11, 10, 14, 9, 8, 7, 6] 8 true) (.path ![2, 3, 11, 10, 12, 13, 14, 9, 8, 7] 9 true))) (.branch 14 4 (.path ![6, 7, 8, 9, 0, 1, 2, 3, 4, 14] 0 false) (.branch 14 11 (.path ![4, 5, 6, 7, 8, 9, 0, 11, 14, 13] 2 false) (.branch 14 10 (.path ![4, 5, 6, 7, 8, 9, 0, 11, 10, 14] 2 false) (.next ![0, 1, 13, 2, 5, 6, 12] 5 sub6)))))))
def sub8 : Cert 10 := (.branch 13 6 (.path ![1, 2, 3, 4, 12, 13, 6, 7, 8, 9] 6 false) (.branch 13 5 (.branch 13 11 (.path ![1, 2, 3, 11, 13, 5, 6, 7, 8, 9] 6 false) (.branch 13 10 (.path ![1, 2, 3, 11, 10, 13, 5, 6, 7, 8] 7 false) (.path ![1, 2, 3, 11, 10, 12, 13, 5, 6, 7] 8 false))) (.branch 13 0 (.path ![8, 7, 6, 5, 4, 3, 2, 1, 0, 13] 1 true) (.branch 13 11 (.next ![1, 2, 12, 3, 6, 7, 0] 4 sub3) (.branch 13 10 (.path ![4, 5, 6, 7, 8, 9, 0, 11, 10, 13] 2 false) (.next ![1, 2, 12, 3, 6, 7, 0] 4 sub7))))))
def sub9 : Cert 10 := (.branch 12 6 (.path ![1, 2, 3, 11, 10, 12, 6, 7, 8, 9] 6 false) (.branch 12 5 (.path ![1, 2, 3, 11, 10, 12, 5, 6, 7, 8] 7 false) (.branch 12 4 (.branch 12 0 (.next ![1, 2, 4, 3, 7, 8, 9] 10 sub8) (.path ![6, 7, 8, 9, 0, 1, 2, 3, 4, 12] 0 false)) (.path ![9, 8, 7, 6, 5, 4, 3, 11, 10, 12] 2 true))))
def tree : Cert 10 := (.next ![1, 2, 3, 11, 7, 8, 9] 10 sub9)

theorem checked : check 6 tree data 12 startTeam 10 = true := by decide +kernel
end Op606Guard.Gate

namespace Op606Guard.Gate
set_option maxHeartbeats 2600000
open Op606Rotation

theorem pure {V : Type*} {G : SimpleGraph V} {t : Nat} (hp : IsPkFree G (10+t))
    (f : SimpleGraph.cycleGraph (10+t) ↪g G) (p r : V)
    (pr : G.Adj p r) (miss : ∀ i, ¬G.Adj r (f i))
    (see : ∀ i, G.Adj p (f i) ↔ i.val=0 ∨ i.val=3) :
    CopsCanWinFrom G (10+t-3) (block (turn f ⟨4,by omega⟩)) r := by
  have a:=start 6 f (by decide) (by decide)
  let z:=sites 6 f (by decide)
  let w:=Function.update z 10 r
  let x:=Function.update w 11 p
  have h1 : View 6 f w 11 (mark (initial 10) 10 0) := by
    apply a.marked 0 (fun j => miss _)
    intro i
    rw [a.base _ i.isLt]
    simp [miss]
  have h : View 6 f x 12 data := by
    apply h1.marked 1033
    · intro j e
      have m:=(see _).mp e
      dsimp [fill] at m
      omega
    intro i
    have bit : ∀ j : Fin 11, (1033:Nat).testBit j.val=true ↔ j.val=0 ∨ j.val=3 ∨ j.val=10 := by decide
    rw [bit]
    by_cases e : i.val<10
    · rw [h1.base _ e,see]
      dsimp [place]
      split_ifs <;> omega
    · have hi:=i.isLt
      have eq : i.val=10 := by omega
      rw [eq]
      simp [w,pr]
  have win : CopsCanWinFrom G (10+t-3) (roster x (fill f 6 h.cut) startTeam) (x 10) := by
    by_contra lose
    exact sound tree hp h lose checked
  have rx : x 10=r := by simp [x,w]
  rw [rx] at win
  have cover (j : Fin (10+t)) (hj : j.val<4 ∨ 6<j.val) :
      ∃ u, block (turn f (⟨4,by omega⟩ : Fin (10+t))) u=f j := by
    let u : Fin (10+t-3):=⟨if 6<j.val then j.val-7 else j.val+10+t-7,
      by have:=j.isLt;split_ifs <;> omega⟩
    refine ⟨u,congrArg f ?_⟩
    change (⟨u.val+3,by have:=u.isLt;omega⟩ : Fin (10+t)) + ⟨4,by omega⟩=j
    apply Fin.ext
    rw [Fin.val_add]
    have hi:=j.isLt
    dsimp [u]
    split
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  have small : ∀ i, startTeam i<10 := by decide
  have inj : Function.Injective startTeam := by
    exact fun i j => (show ∀ i j, startTeam i=startTeam j → i=j by decide) i j
  refine rearrange (h.injective startTeam small inj) ?_ win
  intro i
  rcases parts h.size i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [named,h.base _ (small j)]
    apply cover
    have hsmall : ∀ u, startTeam u<4 ∨ 6<startTeam u := by decide
    have:=hsmall j
    dsimp [place];split <;> omega
  · rw [guard,fill]
    apply cover
    dsimp; omega

end Op606Guard.Gate

theorem pk_free_hole_dominated_far_region_of_length_at_least_eight {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : Nat} [NeZero k] (lo : 8 ≤ k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ i, G.Adj q (f i))
    (dom : ∃ a, ∀ x∈R, a=x ∨ G.Adj a x) (r : V) (hr : r∈R) :
    CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  by_cases hi : k ≤ 10
  · exact pk_free_hole_dominated_far_region_of_length_eight_to_ten G hc lo hi hp f R conn far boundary dom r hr
  obtain ⟨t,rfl⟩ : ∃ t, k=10+t := ⟨k-10,by omega⟩
  by_contra lose
  obtain ⟨p,_,full,profile⟩:=pk_free_hole_dominated_region_loss_requires_pure_three_step_gate G hc
    (by omega) hp f R conn far boundary dom r hr lose 0
  have shape (i) : G.Adj p (f i) ↔ i.val=0 ∨ i.val=3 := by
    rw [profile,add_zero]
    have three : (3:Fin (10+t)).val=3 := by
      exact Nat.mod_eq_of_lt (by omega : 3<10+t)
    simp only [Fin.ext_iff,Fin.val_zero,three]
  apply lose
  apply Op606Gap.bring (by omega) hp f R far (fun q g => boundary q g.1 g.2) 4 _ r hr
  intro x hx
  have phase := Op606FourSites.phase_eq (by omega : 6 ≤ 10+t) (⟨4,by omega⟩ : Fin (10+t))
  unfold Op606Gap.orientation
  rw [show Op606Rotation.phase (10+t) 4=⟨4,by omega⟩ from phase]
  exact Op606Guard.Gate.pure hp f p x (full _ hx) (fun i => (far _ hx i).2) shape
