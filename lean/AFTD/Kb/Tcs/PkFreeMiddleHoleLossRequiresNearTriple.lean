import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeSixHoleSingletonDeepRobberOfAntipodalOrAlternatingExits
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# pk_free_middle_hole_loss_requires_near_triple

Topic: graphs   Node: 40eeb2dc3709

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Uniform middle-hole reduction for all k at least seven. Experiment 69335.

Let k be at least seven. Label an induced cycle of length k cyclically from 0 in a graph without induced paths on k vertices. If cops occupying sites 3 through k−1 cannot catch a robber at 1, moving the cop on 3 to 2 leaves a losing reply whose cycle neighbors are exactly sites 0, 1 and 3.
-/

namespace Op606Relay
open Op606Tableau (Mem put)
open Op606StretchedPath (consecutive forbid)
open Op606Long (cycle_adjacency cyclic)
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

def cut (i j : Nat) := (i=6 ∧ j=0) ∨ (i=0 ∧ j=6)

variable {V : Type*} {G : SimpleGraph V} {t : Nat}
  {f : SimpleGraph.cycleGraph (7+t) ↪g G} {x : Nat → V} {n : Nat} {m : Mem}

def fill (f : SimpleGraph.cycleGraph (7+t) ↪g G) (j : Fin t) : V :=
  f ⟨7+j.val,by have:=j.isLt; omega⟩

structure View (f : SimpleGraph.cycleGraph (7+t) ↪g G) (x : Nat → V) (n : Nat) (m : Mem) : Prop where
  large : 7≤n
  base : ∀ i (hi : i<7), x i=f ⟨i,by omega⟩
  clearTail : ∀ i, 7 ≤ i → i<n → ∀ j, ¬G.Adj (x i) (fill f j)
  graph : ∀ i j b, m i j=some b → i<n ∧ j<n ∧ (G.Adj (x i) (x j) ↔ b=true ∧ (t=0 ∨ ¬cut i j))

theorem View.set (h : View f x n m) {i j b} (hi : i<n) (hj : j<n) (new : 7 ≤ i)
    (e : G.Adj (x i) (x j) ↔ b=true) : View f x n (put m i j b) := by
  refine ⟨h.large,h.base,h.clearTail,?_⟩
  intro u v z get
  unfold put at get
  split at get
  next alt =>
    cases Option.some.inj get
    rcases alt with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine ⟨hi,hj,e.trans (iff_self_and.mpr ?_)⟩
      intro _
      exact .inr (by unfold cut; omega)
    · refine ⟨hj,hi,(G.adj_comm _ _).trans (e.trans (iff_self_and.mpr ?_))⟩
      intro _
      exact .inr (by unfold cut; omega)
  next => exact h.graph _ _ _ get

theorem View.extend (h : View f x n m) {y : V} (hy : ∀ j, ¬G.Adj y (fill f j)) :
    View f (Function.update x n y) (n+1) m := by
  have hn:=h.large
  refine ⟨by omega,?_,?_,?_⟩
  · intro i hi
    rw [Function.update_of_ne (show i≠n by omega),h.base i hi]
  · intro i hi hi' j
    by_cases e : i=n
    · subst i; simpa using hy j
    · rw [Function.update_of_ne e]
      exact h.clearTail i hi (by omega) j
  · intro i j b e
    obtain ⟨hi,hj,r⟩:=h.graph i j b e
    rw [Function.update_of_ne (ne_of_lt hi),Function.update_of_ne (ne_of_lt hj)]
    exact ⟨by omega,by omega,r⟩

theorem View.cross (h : View f x n m) (i : Nat) (hi : i<n) (j : Fin t) :
    G.Adj (x i) (fill f j) ↔ (i=6 ∧ j.val=0) ∨ (i=0 ∧ j.val+1=t) := by
  by_cases h7 : i<7
  · rw [h.base _ h7,fill,f.map_rel_iff,cycle_adjacency (by omega)]
    have:=j.isLt
    dsimp only [cyclic]
    omega
  · exact iff_of_false (h.clearTail i (by omega) hi j) (by omega)

def initial : Mem := fun i j =>
  if i<7 ∧ j<7 then some (decide (i+1=j ∨ j+1=i ∨ (i=0 ∧ j=6) ∨ (i=6 ∧ j=0))) else none

def sites (f : SimpleGraph.cycleGraph (7+t) ↪g G) (i : Nat) : V :=
  f ⟨if i<7 then i else 0,by split <;> omega⟩

theorem start (f : SimpleGraph.cycleGraph (7+t) ↪g G) : View f (sites f) 7 initial := by
  have base (i : Nat) (hi : i<7) : sites f i=f ⟨i,by omega⟩ := by simp [sites,hi]
  refine ⟨by decide,base,fun i a b => by omega,?_⟩
  intro i j b e
  unfold initial at e
  split at e
  next bounds =>
    cases Option.some.inj e
    refine ⟨bounds.1,bounds.2,?_⟩
    rw [base i bounds.1,base j bounds.2,f.map_rel_iff,cycle_adjacency (by omega),decide_eq_true_eq]
    dsimp only [cyclic,cut]
    omega
  next => contradiction

theorem insert {V : Type*} {G : SimpleGraph V} {n t : Nat} (hn : 4≤n) (hp : IsPkFree G (n+t))
    (c : Nat) (hc : c<n) (P : Fin n → V) (M : Fin t → V)
    (old : ∀ i j : Fin n, G.Adj (P i) (P j) ↔ consecutive i.val j.val ∧
      (t=0 ∨ ¬((i.val=c ∧ j.val=c+1) ∨ (i.val=c+1 ∧ j.val=c))))
    (inside : ∀ i j : Fin t, G.Adj (M i) (M j) ↔ consecutive i.val j.val)
    (cross : ∀ (i : Fin n) (j : Fin t), G.Adj (P i) (M j) ↔
      (i.val=c ∧ j.val=0) ∨ (i.val=c+1 ∧ j.val+1=t)) : False := by
  let F (i : Fin (n+t)) : V := if h : i.val≤c then P ⟨i.val,by omega⟩
    else if h' : i.val≤c+t then M ⟨i.val-(c+1),by omega⟩
    else P ⟨i.val-t,by have:=i.isLt; omega⟩
  apply forbid (by omega) hp F
  intro i j
  have il:=i.isLt
  have jl:=j.isLt
  dsimp only [F]
  split_ifs <;>
    first
    | (rw [old]; dsimp only [consecutive]; omega)
    | (rw [inside]; dsimp only [consecutive]; omega)
    | (rw [cross]; dsimp only [consecutive]; omega)
    | (rw [G.adj_comm,cross]; dsimp only [consecutive]; omega)

theorem View.impossible (h : View f x n m) (hp : IsPkFree G (7+t))
    (w : Fin 7 → Nat) (c : Nat) (rev : Bool) (hc : c<7)
    (bounds : ∀ i, w i<n)
    (pattern : ∀ i j, i≠j → m (w i) (w j) = some (decide (i.val+1=j.val ∨ j.val+1=i.val)))
    (pos : ∀ i, (w i=(if rev then 0 else 6) ↔ i.val=c) ∧
      (w i=(if rev then 6 else 0) ↔ i.val=c+1)) : False := by
  let F (j : Fin t) := fill f (if rev then j.rev else j)
  apply insert (by decide) hp c hc (fun i => x (w i)) F
  · intro i j
    by_cases e : i=j
    · subst j
      simp [consecutive]
    rw [(h.graph _ _ _ (pattern i j e)).2.2,decide_eq_true_eq]
    cases rev
    · simp only [Bool.false_eq_true,↓reduceIte] at pos
      simp only [cut,(pos i).1,(pos i).2,(pos j).1,(pos j).2,consecutive]
    · simp only [↓reduceIte] at pos
      simp only [cut,(pos i).1,(pos i).2,(pos j).1,(pos j).2,consecutive]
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


structure Team where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def roster (f : SimpleGraph.cycleGraph (7+t) ↪g G) (x : Nat → V) (p : Team)
    (i : Fin (7+t-3)) : V :=
  if i.val=0 then x p.a else if i.val=1 then x p.b else if i.val=2 then x p.c else
  if p.d=6 then f ⟨i.val+3,by have:=i.isLt; omega⟩ else
  if h : i.val+4<7+t then f ⟨i.val+4,h⟩ else x p.d

def inTeam (p : Team) (i : Nat) := i=p.a ∨ i=p.b ∨ i=p.c ∨ i=p.d

instance (p : Team) (i : Nat) : Decidable (inTeam p i) := by unfold inTeam; infer_instance

theorem View.has (h : View f x n m) (p : Team) {j} (atSite : inTeam p j) :
    ∃ i, roster f x p i=x j := by
  rcases atSite with e|e|e|e
  · exact ⟨⟨0,by omega⟩,by simp [roster,e]⟩
  · exact ⟨⟨1,by omega⟩,by simp [roster,e]⟩
  · exact ⟨⟨2,by omega⟩,by simp [roster,e]⟩
  · by_cases d : p.d=6
    · refine ⟨⟨3,by omega⟩,?_⟩
      rw [e,d,h.base 6 (by decide)]
      simp [roster,d]
    · refine ⟨⟨3+t,by omega⟩,?_⟩
      unfold roster
      dsimp only
      split_ifs <;> first | omega | rw [e]

theorem tail_cop (f : SimpleGraph.cycleGraph (7+t) ↪g G) (x : Nat → V) (p : Team) (j : Fin t) :
    ∃ i, roster f x p i=fill f j := by
  have := j.isLt
  by_cases d : p.d=6
  · refine ⟨⟨4+j.val,by omega⟩,?_⟩
    unfold roster fill
    dsimp only
    split_ifs <;> first | omega | congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  · refine ⟨⟨3+j.val,by omega⟩,?_⟩
    unfold roster fill
    dsimp only
    split_ifs <;> first | omega | congr 1 <;> apply Fin.ext <;> dsimp <;> omega

def can (m : Mem) (i j : Nat) := i=j ∨ (m i j=some true ∧ (i≠6 ∨ j≠0) ∧ (i≠0 ∨ j≠6))

instance (m : Mem) (i j : Nat) : Decidable (can m i j) := by unfold can; infer_instance

theorem View.step (h : View f x n m) {i j} (go : can m i j) :
    x j=x i ∨ G.Adj (x i) (x j) := by
  rcases go with e|⟨e,r,s⟩
  · exact .inl (congrArg x e.symm)
  · exact .inr ((h.graph _ _ _ e).2.2.mpr ⟨rfl,.inr (by unfold cut; omega)⟩)

theorem View.move (h : View f x n m) (p q : Team)
    (go : can m p.a q.a ∧ can m p.b q.b ∧ can m p.c q.c ∧
      ((p.d=6 ∧ (q.d=6 ∨ q.d=0)) ∨ (p.d≠6 ∧ q.d≠6 ∧ can m p.d q.d))) :
    ∀ i, roster f x q i=roster f x p i ∨ G.Adj (roster f x p i) (roster f x q i) := by
  intro i
  have hi:=i.isLt
  unfold roster
  split
  · exact h.step go.1
  split
  · exact h.step go.2.1
  split
  · exact h.step go.2.2.1
  rcases go.2.2.2 with ⟨a,b|b⟩|⟨a,b,d⟩
  · simp [a,b]
  · simp only [a,b,show (0:Nat)≠6 by decide,↓reduceIte]
    right
    split
    · rw [f.map_rel_iff,cycle_adjacency (by omega)]
      dsimp [cyclic]; omega
    · rw [h.base 0 (by decide),f.map_rel_iff,cycle_adjacency (by omega)]
      dsimp [cyclic]; omega
  · simp only [a,b,↓reduceIte]
    split
    · exact .inl rfl
    · exact h.step d

def after (m : Mem) (n r : Nat) (p : Team) : Mem :=
  put (put (put (put (put m n r true) n p.a false) n p.b false) n p.c false) n p.d false

def Loss (f : SimpleGraph.cycleGraph (7+t) ↪g G) (x : Nat → V) (p : Team) (r : Nat) :=
  ¬CopsCanWinFrom G (7+t-3) (roster f x p) (x r)

theorem View.advance (h : View f x n m) {p r} (lose : Loss f x p r) (q : Team) (u : Nat)
    (bd : r<n ∧ q.a<n ∧ q.b<n ∧ q.c<n ∧ q.d<n)
    (go : can m p.a q.a ∧ can m p.b q.b ∧ can m p.c q.c ∧
      ((p.d=6 ∧ (q.d=6 ∨ q.d=0)) ∨ (p.d≠6 ∧ q.d≠6 ∧ can m p.d q.d)))
    (hit : inTeam q u ∧ m u r=some true ∧ (u≠6 ∨ r≠0) ∧ (u≠0 ∨ r≠6)) :
    ∃ y : V, let x' := Function.update x n y
             View f x' (n+1) (after m n r q) ∧ Loss f x' q n := by
  have hn:=h.large
  have ex : ∃ y, (y=x r ∨ G.Adj (x r) y) ∧ ¬ CopsCanWinFrom G (7+t-3) (roster f x q) y := by
    by_contra! none
    exact lose (.step _ _ _ (h.move p q go) none)
  obtain ⟨y,mv,lost⟩:=ex
  have safe (i) : ¬G.Adj y (roster f x q i) :=
    fun e => lost (Op606Rotation.covered_win ⟨i,Or.inr e.symm⟩)
  have miss (j) (hj : inTeam q j) : ¬G.Adj y (x j) := by
    obtain ⟨i,e⟩:=h.has q hj
    rw [← e]; exact safe i
  have hr : G.Adj (x u) (x r) :=
    (h.graph u r _ hit.2.1).2.2.mpr ⟨rfl,.inr (by have:=hit.2.2; unfold cut; omega)⟩
  have xy := mv.resolve_left (fun e => miss u hit.1 (e.symm ▸ hr.symm))
  have tail (j) : ¬G.Adj y (fill f j) := by
    obtain ⟨i,e⟩:=tail_cop f x q j
    rw [← e]; exact safe i
  let x' := Function.update x n y
  have same (i : Nat) (hi : i<n) : x' i=x i := Function.update_of_ne (ne_of_lt hi) ..
  have fresh : x' n=y := Function.update_self ..
  have rel : G.Adj (x' n) (x' r) ↔ true=true := by simp [fresh,same r bd.1,xy.symm]
  have avoid (j) (hj : inTeam q j) : G.Adj (x' n) (x' j) ↔ false=true := by
    have small : j<n := by unfold inTeam at hj; omega
    simp [fresh,same _ small,miss j hj]
  have h1 := (h.extend tail).set (i:=n) (j:=r) (by omega) (by omega) hn rel
  have h2 := h1.set (i:=n) (j:=q.a) (by omega) (by omega) hn (avoid _ (.inl rfl))
  have h3 := h2.set (i:=n) (j:=q.b) (by omega) (by omega) hn (avoid _ (.inr (.inl rfl)))
  have h4 := h3.set (i:=n) (j:=q.c) (by omega) (by omega) hn (avoid _ (.inr (.inr (.inl rfl))))
  have h5 := h4.set (i:=n) (j:=q.d) (by omega) (by omega) hn (avoid _ (.inr (.inr (.inr rfl))))
  have eq : roster f x' q = roster f x q := by
    funext i
    simp only [roster,same _ bd.2.1,same _ bd.2.2.1,same _ bd.2.2.2.1,same _ bd.2.2.2.2]
  refine ⟨y,h5,?_⟩
  change ¬CopsCanWinFrom G (7+t-3) (roster f x' q) (x' n)
  rwa [fresh,eq]


theorem View.branch (h : View f x n m) (i j : Nat) (bd : 7 ≤ i ∧ i<n ∧ j<n)
    (yes : View f x n (put m i j true) → False) (no : View f x n (put m i j false) → False) :
    False := by
  by_cases e : G.Adj (x i) (x j)
  · exact yes (h.set bd.2.1 bd.2.2 bd.1 (by simp [e]))
  · exact no (h.set bd.2.1 bd.2.2 bd.1 (by simp [e]))

theorem View.force (h : View f x 8 (after initial 7 1 ⟨2,4,5,6⟩))
    (hp : IsPkFree G (7+t)) (lose : Loss f x ⟨2,4,5,6⟩ 7) :
    ∀ i, G.Adj (x 7) (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3 := by
  have one : G.Adj (x 7) (x 1) := (h.graph 7 1 true (by decide)).2.2.mpr
    ⟨rfl,.inr (by unfold cut; omega)⟩
  have three : G.Adj (x 7) (x 3) := by
    by_contra no
    have hh:=h.set (i:=7) (j:=3) (b:=false) (by decide) (by decide) (by decide) (by simp [no])
    exact hh.impossible hp ![7,1,2,3,4,5,6] 6 false (by decide) (by decide) (by decide +kernel) (by decide)
  have zero : G.Adj (x 7) (x 0) := by
    by_contra no
    have h' := h.set (i:=7) (j:=3) (b:=true) (by decide) (by decide) (by decide) (by simp [three])
    have h7 := h'.set (i:=7) (j:=0) (b:=false) (by decide) (by decide) (by decide) (by simp [no])
    obtain ⟨y8,h8,l8⟩:=h7.advance lose ⟨2,3,5,6⟩ 3 (by decide) (by decide +kernel) (by decide +kernel)
    apply h8.branch 8 0 (by decide)
    · intro h80
      exact h80.impossible hp ![5,6,0,8,7,3,2] 1 false (by decide) (by decide) (by decide +kernel) (by decide)
    · intro h80
      apply h80.branch 8 4 (by decide)
      · intro h804
        apply h804.branch 8 1 (by decide)
        · intro h8041
          obtain ⟨y9,h9,l9⟩:=h8041.advance l8 ⟨2,3,4,0⟩ 4 (by decide) (by decide +kernel) (by decide +kernel)
          apply h9.branch 9 6 (by decide)
          · intro h96
            exact h96.impossible hp ![0,6,9,8,4,3,2] 0 true (by decide) (by decide) (by decide +kernel) (by decide)
          · intro h96
            apply h96.branch 9 5 (by decide)
            · intro h965
              apply h965.branch 9 7 (by decide)
              · intro h9657
                exact h9657.impossible hp ![0,6,5,9,7,3,2] 0 true (by decide) (by decide) (by decide +kernel) (by decide)
              · intro h9657
                exact h9657.impossible hp ![0,6,5,9,8,7,3] 0 true (by decide) (by decide) (by decide +kernel) (by decide)
            · intro h965
              apply h965.branch 9 1 (by decide)
              · intro h9651
                exact h9651.impossible hp ![3,4,5,6,0,1,9] 3 false (by decide) (by decide) (by decide +kernel) (by decide)
              · intro h9651
                apply h9651.branch 9 7 (by decide)
                · intro h96517
                  exact h96517.impossible hp ![4,5,6,0,1,7,9] 2 false (by decide) (by decide) (by decide +kernel) (by decide)
                · intro h96517
                  obtain ⟨y10,h10,l10⟩:=h96517.advance l9 ⟨2,3,8,1⟩ 8 (by decide) (by decide +kernel) (by decide +kernel)
                  apply h10.branch 10 6 (by decide)
                  · intro h106
                    exact h106.impossible hp ![3,2,1,8,9,10,6] 6 false (by decide) (by decide) (by decide +kernel) (by decide)
                  · intro h106
                    apply h106.branch 10 5 (by decide)
                    · intro h1065
                      exact h1065.impossible hp ![2,1,8,9,10,5,6] 6 false (by decide) (by decide) (by decide +kernel) (by decide)
                    · intro h1065
                      apply h1065.branch 10 0 (by decide)
                      · intro h10650
                        apply h10650.branch 10 7 (by decide)
                        · intro h106507
                          exact h106507.impossible hp ![5,6,0,10,7,3,2] 1 false (by decide) (by decide) (by decide +kernel) (by decide)
                        · intro h106507
                          exact h106507.impossible hp ![2,3,7,8,9,10,0] 6 true (by decide) (by decide) (by decide +kernel) (by decide)
                      · intro h10650
                        exact h10650.impossible hp ![5,6,0,1,8,9,10] 1 false (by decide) (by decide) (by decide +kernel) (by decide)
        · intro h8041
          exact h8041.impossible hp ![6,0,1,2,3,4,8] 0 false (by decide) (by decide) (by decide +kernel) (by decide)
      · intro h804
        exact h804.impossible hp ![0,6,5,4,3,7,8] 0 true (by decide) (by decide) (by decide +kernel) (by decide)
  intro i
  by_cases hi : i.val<7
  · rw [← show x i.val=f i from h.base _ hi]
    have other (j) (hj : inTeam ⟨2,4,5,6⟩ j) : ¬G.Adj (x 7) (x j) := by
      obtain ⟨u,e⟩:=h.has _ hj
      exact fun a => lose (Op606Rotation.covered_win ⟨u,.inr (e.symm ▸ a.symm)⟩)
    have cases : i.val=0 ∨ i.val=1 ∨ i.val=3 ∨ inTeam ⟨2,4,5,6⟩ i.val := by
      dsimp [inTeam]; omega
    rcases cases with a|a|a|a
    · simp [a,zero]
    · simp [a,one]
    · simp [a,three]
    · exact iff_of_false (other _ a) (by dsimp [inTeam] at a; omega)
  · have il:=i.isLt
    let j : Fin t := ⟨i.val-7,by omega⟩
    have e : fill f j=f i := by unfold fill; congr 1; apply Fin.ext; dsimp [j]; omega
    rw [← e]
    exact iff_of_false (h.clearTail 7 (by decide) (by decide) j) (by omega)

end Op606Relay

theorem pk_free_middle_hole_loss_requires_near_triple {V : Type*} (G : SimpleGraph V)
    {k : Nat} (hk : 7≤k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) (f ⟨1,by omega⟩)) :
    ∃ y, (∀ i, G.Adj y (f i) ↔ i.val=0 ∨ i.val=1 ∨ i.val=3) ∧
      ¬CopsCanWinFrom G (k-3) (fun i => if i.val=0 then f ⟨2,by omega⟩ else Op606Rotation.block f i) y := by
  obtain ⟨t,rfl⟩ : ∃ t, k=7+t := ⟨k-7,by omega⟩
  have eq : Op606Relay.roster f (Op606Relay.sites f) ⟨3,4,5,6⟩ = Op606Rotation.block f := by
    funext i
    unfold Op606Relay.roster Op606Relay.sites Op606Rotation.block
    dsimp only
    split_ifs <;> first | omega | congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  have l : Op606Relay.Loss f (Op606Relay.sites f) ⟨3,4,5,6⟩ 1 := by
    unfold Op606Relay.Loss
    rw [eq]
    exact lose
  obtain ⟨y,h,ly⟩ := (Op606Relay.start f).advance l ⟨2,4,5,6⟩ 2 (by decide) (by decide) (by decide)
  have profile := h.force hp ly
  let x := Function.update (Op606Relay.sites f) 7 y
  have ey : x 7=y := Function.update_self ..
  change ∀ i, G.Adj (x 7) (f i) ↔ _ at profile
  rw [ey] at profile
  refine ⟨y,profile,?_⟩
  have e : Op606Relay.roster f x ⟨2,4,5,6⟩ =
      fun i => if i.val=0 then f ⟨2,by omega⟩ else Op606Rotation.block f i := by
    funext i
    change Op606Relay.View f x 8 _ at h
    simp only [Op606Relay.roster,h.base 2 (by decide),h.base 4 (by decide),h.base 5 (by decide),
      Op606Rotation.block,↓reduceIte]
    split_ifs <;> first | rfl | congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  change ¬CopsCanWinFrom G _ (Op606Relay.roster f x ⟨2,4,5,6⟩) (x 7) at ly
  rwa [ey,e] at ly
