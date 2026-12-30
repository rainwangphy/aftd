import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleCopBoundOfLocalTriangleAndDegreeConditions
import AFTD.Kb.Tcs.LongHoleTriangleFreeFailureForcesFan
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_cop_bound_of_degree_and_common_neighbors

Topic: graphs   Node: 250fba0aa83b

Provenance: original. Related work: Partial answer to OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 at https://hexagonmath.org/pdf/2612.03129v1 gives t−4 when one of the lengths 4 through t−1 is absent. Uses the pursuit and permutation methods of AFTD OP-606.

Let V be a finite type and G a finite connected simple graph on V with decidable adjacency. Let t be a natural number at least seven. Assume that G has no induced cycle of length at least t. Suppose that for all vertices a,b,x,y,z the following implication holds. If a and b are adjacent, x and y are distinct and nonadjacent, x and y are both adjacent to each of a,b,z, and z is distinct from and nonadjacent to both a and b, then the degree of a in G is at most 4. Suppose also that the degree of every vertex of G is at most t−3. Then t−4 cops have a winning strategy in G.
-/

namespace LongHoleHistory
open LongHoleTrace LongHolePair LongHoleFan LongHoleDegree
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {m c j : ℕ}
set_option maxHeartbeats 2000000

def turnTo (c j : ℕ) (p : ℕ → V) (x : V) (i : Fin c) :=
  if i.val=0 then x else aim c j p i

def offered (G : SimpleGraph V) (p : ℕ → V) (B : Fin c → V) :=
  ∃ C : Fin c → V, (¬CopsCanWinFrom G c C (p 0)) ∧ ∀ i, near G (C i) (B i)

def tail (p : ℕ → V) := fun i => p (i+1)

def behind (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) :=
  ¬CopsCanWinFrom G c (aim c 1 (tail p)) (p 0)

def prior (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) :=
  (ready G c 2 p ∧ (ready G c 3 p ∨ (∃ w, G.Adj w (p 1) ∧ G.Adj w (p 2) ∧ ¬near G w (p 0)) ∨
    ¬ CopsCanWinFrom G c (aim c 2 (tail p)) (p 0))) ∨
  (behind G c p ∧ (ready G c 2 (tail p) ∨ behind G c (tail p)))

theorem prior.start (r : prior G c p) : ready G c 2 p ∨ behind G c p :=
  r.imp And.left And.left

def flexible (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) :=
  prior G c p ∧ wide G c p ∧ ∀ (j : ℕ), 2 ≤ j → j ≤ c+1 → ready G c j p ∨
    ∀ x, G.Adj x (p (c+2)) → offered G p (turnTo c j p x)

theorem canonical (h : line G p)
    (l : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0)) : flexible G c p :=
  ⟨.inl ⟨readyA _ h l,.inl (readyA _ h l)⟩,⟨_,l,fun _ => .inl rfl⟩,fun j _ _ => .inl (readyA j h l)⟩

theorem extend (pc : 3 ≤ c) (h : line G p)
    (lj : 1 ≤ j) (uj : j ≤ c+1) {C : Fin c → V} {z : V}
    (l : ¬ CopsCanWinFrom G c C z)
    (old : j=1 → ready G c 2 p ∨ behind G c p)
    (shape : ∀ i, C i = aim c j p i ∨ (i.val=0 ∧ 2 ≤ j ∧
        G.Adj (C i) (p 0) ∧ G.Adj (C i) (p 1))) :
    flexible G c (front z p) := by
  have middle (i : Fin c) : near G (C i) (p (i.val+1)) := by
    rcases shape i with eq|⟨eq,_,_,e⟩
    · rw [eq,aim]
      split
      · exact .inl rfl
      · exact flip (h (i.val+1))
    rw [eq]; exact .inr e
  have early (i : Fin c) (b : i.val+2 ≤ j) : near G (C i) (p i.val) := by
    rcases shape i with eq|⟨eq,_,e,_⟩
    · rw [eq,aim,if_pos b]
      exact flip (h i.val)
    rw [eq]; exact .inr e
  have regular (k : ℕ) (hk : k ≤ j) : ready G c k (front z p) := by
    refine ⟨C,l,?_⟩
    intro i
    unfold aim
    split
    · exact early i (by omega)
    · exact middle i
  have mem : prior G c (front z p) := by
    by_cases one : j=1
    · subst j
      have eq : C = aim c 1 p := funext fun i =>
        (shape i).resolve_right fun t => by have := t.2.1; omega
      rw [eq] at l
      exact .inr ⟨l,old rfl⟩
    refine .inl ⟨regular _ (by omega),?_⟩
    by_cases good : 3 ≤ j
    · exact .inl (regular _ good)
    have two : j=2 := by omega
    subst j
    right
    by_cases eq : C = aim c 2 p
    · rw [eq] at l
      exact .inr l
    left
    obtain ⟨i,ne⟩ := Function.ne_iff.mp eq
    obtain ⟨_,_,a,b⟩ := (shape i).resolve_left ne
    exact ⟨C i,a,b,fun e => l (Op606Rotation.covered_win ⟨i,e⟩)⟩
  refine ⟨mem,⟨C,l,fun i => middle i⟩,?_⟩
  intro k lk uk
  by_cases e : k ≤ j
  · left
    refine ⟨C,l,?_⟩
    intro i
    unfold aim
    split
    · exact early i (by omega)
    · exact middle i
  right
  intro x ex
  let rot := rotate c (c+1) (by omega) le_rfl
  have lost : ¬CopsCanWinFrom G c (fun i => C (rot i)) z := by
    intro w
    have a := Op606Triangle.reindex rot.symm w
    simp only [Equiv.apply_symm_apply] at a
    exact l a
  refine ⟨_,lost,?_⟩
  intro i
  have val : (rot i).val = if i.val=0 then c+1-2 else i.val-1 := by
    change (if i.val=0 then c+1-2 else if i.val+2 ≤ c+1 then i.val-1 else i.val) = _
    rw [if_pos (by omega : i.val+2 ≤ c+1)]
  change near G (C (rot i)) (turnTo c k (front z p) x i)
  unfold turnTo
  by_cases v : i.val=0
  · rw [if_pos v]
    rw [if_pos v] at val
    rcases shape (rot i) with eq|⟨zero,_⟩
    · rw [eq,aim,if_neg (by omega),show (rot i).val+2=c+1 by omega]
      exact .inr ex.symm
    omega
  rw [if_neg v] at val
  rw [if_neg v,aim]
  split
  · change near G (C (rot i)) (p i.val)
    rw [show i.val=(rot i).val+1 by omega]
    exact middle _
  · change near G (C (rot i)) (p (i.val+1))
    rcases shape (rot i) with eq|⟨zero,lb,_⟩
    · rw [eq,aim]
      split
      · rw [show (rot i).val+1=i.val by omega]
        exact h _
      · rw [show (rot i).val+2=i.val+1 by omega]
        exact .inl rfl
    omega

theorem normal (pc : 3 ≤ c) (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (mx : ∀ u, Path G u (m+1) → ¬flexible G c u)
    (lj : 2 ≤ j) (uj : j ≤ c+1) (act : ready G c j p) :
    ∃ y, exitAt G p c j y := by
  have stop (y) (hp : Path G (front y p) (m+1)) (l : ¬CopsCanWinFrom G c (aim c j p) y) :
      False := mx _ hp (extend pc h.walk (by omega) uj l (by intros; omega) (fun _ => .inl rfl))
  obtain ⟨y,e,ej,_,free⟩ := openGap h lj uj size hh act stop
  refine ⟨y,e,fun eq => free 1 le_rfl (by omega) (by omega) (.inl eq),
    fun i pi bi => ⟨fun a => ?_,fun eq => eq.symm ▸ ej⟩⟩
  exact Classical.byContradiction fun ne => free i pi bi ne (.inr a)


theorem many [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c) (h : Path G p m)
    (size : c+1 ≤ m) (wit : ∀ i, 2 ≤ i → i ≤ c+1 → ∃ y, exitAt G p c i y)
    (extra : ∀ x, exitAt G p c 3 x → ∃ y, G.Adj y (p 0) ∧ y≠p 1 ∧ y≠x ∧
      ∀ i, 2 ≤ i → i ≤ c+1 → i≠3 → ¬exitAt G p c i y) : c+2 ≤ G.degree (p 0) := by
  classical
  have e : G.Adj (p 0) (p 1) := h.edge 0 (by omega)
  obtain ⟨x,ex⟩ := wit 3 (by omega) (by omega)
  obtain ⟨y,adj,diff,neq,other⟩ := extra x ex
  obtain ⟨T,sub,num,mem⟩ := grow (G:=G) (p:=p) (c:=c) (b:=c+1) (fun i z => i=3 → z=x) {p 1}
    (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr e))
    (fun i l u => by
      by_cases eq : i=3
      · subst i; exact ⟨x,ex,by simpa using ex.2.1,fun _ => rfl⟩
      obtain ⟨z,t⟩ := wit i (by omega) u
      exact ⟨z,t,by simpa using t.2.1,fun a => (eq a).elim⟩) le_rfl (by omega) le_rfl
  rw [Finset.card_singleton] at num
  have out : y ∉ T := by
    intro hit
    rcases mem _ hit with eq|⟨i,l,u,t,tag⟩
    · exact diff (Finset.mem_singleton.mp eq)
    exact other i l u (fun e => neq (tag e)) t
  have bound := Finset.card_le_card (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr adj.symm) sub)
  rw [Finset.card_insert_of_notMem out,G.card_neighborFinset_eq_degree] at bound
  omega

theorem aligned [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c) (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (mx : ∀ u, Path G u (m+1) → ¬flexible G c u)
    (l : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0)) :
    c+2 ≤ G.degree (p 0) := by
  apply many pc h size (fun j lj uj => normal pc h size hh mx lj uj (readyA j h.walk l))
  intro x ex
  let B := thrust c 3 p x
  have atX : B ⟨1,by omega⟩ = x := by simp [B,thrust]
  have mv (i : Fin c) : B i = p (i.val+2) ∨ G.Adj (p (i.val+2)) (B i) := by
    unfold B thrust
    split
    · rename_i eq
      exact .inr ((ex.2.2 _ (by omega) (by omega)).mpr eq).symm
    · exact .inl rfl
  obtain ⟨y,hy,loss⟩ : ∃ y, (y=p 0 ∨ G.Adj (p 0) y) ∧ ¬CopsCanWinFrom G c B y := by
    by_contra! win
    exact l (.step _ _ B mv win)
  have safe (i) : ¬near G y (B i) :=
    fun z => loss (Op606Rotation.covered_win ⟨i,flip z⟩)
  have miss : ¬near G y x := atX ▸ safe ⟨1,by omega⟩
  have e : G.Adj y (p 0) :=
    (hy.resolve_left fun eq => miss (.inr (eq.symm ▸ ex.1.symm))).symm
  have clear (a) (la : 2 ≤ a) (ua : a ≤ c+1) (ne : a≠3) : ¬near G y (p a) := by
    have t := safe ⟨a-2,by omega⟩
    simpa [B,thrust,Nat.sub_add_cancel la,ne] using t
  have diff : y ≠ p 1 := by
    intro eq
    exact clear 2 le_rfl (by omega) (by omega) (.inr (eq.symm ▸ h.edge 1 (by omega)))
  exact ⟨y,e,diff,fun eq => miss (.inl eq), fun i li ui ne t =>
    clear i li ui ne (.inr ((t.2.2 i (by omega) ui).mpr rfl))⟩


theorem saturated [Fintype V] [DecidableRel G.Adj] {v a b d e : V}
    (bd : G.degree v ≤ 4) (A : G.Adj a v) (B : G.Adj b v) (D : G.Adj d v) (E : G.Adj e v)
    (ab : a≠b) (ad : a≠d) (ae : a≠e) (bd' : b≠d) (be : b≠e) (de : d≠e)
    (z) (hz : G.Adj z v) : z=a ∨ z=b ∨ z=d ∨ z=e := by
  classical
  have sub : ({a,b,d,e} : Finset V) ⊆ G.neighborFinset v := by
    intro u mem
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem with rfl|rfl|rfl|rfl
    · exact A.symm
    · exact B.symm
    · exact D.symm
    · exact E.symm
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [G.card_neighborFinset_eq_degree]
    simpa [ab,ad,ae,bd',be,de] using bd)
  have h := (G.mem_neighborFinset _ _).mpr hz.symm
  rw [← eq] at h
  simpa using h

theorem reply {C B : Fin c → V} {r : V} (l : ¬ CopsCanWinFrom G c C r)
    (mv : ∀ i, near G (C i) (B i)) (danger : ∃ i, G.Adj (B i) r) :
    ∃ x, G.Adj x r ∧ (¬CopsCanWinFrom G c B x) ∧ ∀ i, ¬near G x (B i) := by
  obtain ⟨i,d⟩ := danger
  obtain ⟨x,hx,lose⟩ : ∃ x, (x=r ∨ G.Adj r x) ∧ ¬CopsCanWinFrom G c B x := by
    by_contra! win
    exact l (.step _ _ B (fun i => (mv i).imp_left Eq.symm) win)
  have safe (i) : ¬near G x (B i) :=
    fun e => lose (Op606Rotation.covered_win ⟨i,flip e⟩)
  exact ⟨x,(hx.resolve_left (fun e => safe i (.inr (e.symm ▸ d.symm)))).symm,lose,safe⟩

theorem forbid (pc : 3 ≤ c) (h : Path G p m) (size : c+2 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (mx : ∀ u, Path G u (m+1) → ¬flexible G c u)
    [Fintype V] [DecidableRel G.Adj] (bd : G.degree (p 0) ≤ 4) (bd' : G.degree (p 1) ≤ 4)
    (r : prior G c p) {x y : V}
    (x0 : G.Adj x (p 0)) (x1 : G.Adj x (p 1)) (xe : G.Adj x (p (c+2)))
    (y0 : G.Adj y (p 0)) (y1 : G.Adj y (p 1)) (ye : G.Adj y (p (c+2)))
    (xy : x ≠ y) : False := by
  have e := h.edge 0 (by omega)
  have d := h.edge 1 (by omega)
  have e12 : G.Adj (p 1) (p 2) := d
  have miss (a) (la : 3 ≤ a) (ua : a ≤ m) : ¬near G (p 1) (p a) :=
    h.far _ _ (by omega) ua
  have a0 : p 0 ≠ p 2 := fun eq => h.far 0 2 le_rfl (by omega) (.inl eq)
  have a2 (z) (az : G.Adj z (p 0)) : p 2 ≠ z :=
    fun eq => h.far 0 2 le_rfl (by omega) (.inr (eq.symm ▸ az.symm))
  have full := saturated bd' e e12.symm x1 y1 a0 x0.ne.symm y0.ne.symm (a2 x x0) (a2 y y0) xy
  let i0 : Fin c := ⟨0,by omega⟩
  let i1 : Fin c := ⟨1,by omega⟩
  let ie : Fin c := ⟨c-1,by omega⟩
  let B := aim c 2 (tail p)
  have b0 : B i0=p 2 := by simp [i0,B,aim,tail]
  have b1 : B i1=p 4 := by simp [i1,B,aim,tail]
  have be : B ie=p (c+2) := by
    simp only [B,aim,tail,ie]
    rw [if_neg (by omega),show c-1+2+1=c+2 by omega]
  have force : ¬ CopsCanWinFrom G c B (p 0) := by
    rcases r with t|⟨base,r2|base'⟩
    · rcases t.2 with three|⟨w,w1,w2,free⟩|l
      · obtain ⟨v,ev⟩ := normal pc h (by omega) hh mx le_rfl (by omega : 2 ≤ c+1) t.1
        obtain ⟨u,eu⟩ := normal pc h (by omega) hh mx (by omega : 2 ≤ 3) (by omega) three
        have nv : ¬ G.Adj v (p 1) := fun a => (by omega : 1≠2) ((ev.2.2 1 le_rfl (by omega)).mp a)
        have nu : ¬ G.Adj u (p 1) := fun a => (by omega : 1≠3) ((eu.2.2 1 le_rfl (by omega)).mp a)
        have fq := saturated bd e.symm x0 y0 ev.1 x1.ne.symm y1.ne.symm ev.2.1.symm xy
          (fun eq => nv (eq ▸ x1)) (fun eq => nv (eq ▸ y1))
        rcases fq _ eu.1 with eq|eq|eq|eq
        · exact (eu.2.1 eq).elim
        · exact (nu (eq.symm ▸ x1)).elim
        · exact (nu (eq.symm ▸ y1)).elim
        · subst u
          have := labels ev eu (by omega) (by omega)
          omega
      · rcases full _ w1 with eq|eq|eq|eq
        · exact (h.far 0 2 le_rfl (by omega) (.inr (eq ▸ w2))).elim
        · exact (w2.ne eq).elim
        · exact (free (.inr (eq.symm ▸ x0))).elim
        · exact (free (.inr (eq.symm ▸ y0))).elim
      exact l
    · obtain ⟨C,l,mv⟩ := r2
      obtain ⟨z,az,lose,free⟩ := answer (by omega) (B:=B) l mv (by
        rw [show (⟨0,by omega⟩ : Fin c) = i0 from rfl,b0]
        exact e12.symm)
      change G.Adj z (p 1) at az
      rcases full _ az with eq|eq|eq|eq
      · rwa [eq] at lose
      · exact (free i0 (.inl (eq.trans b0.symm))).elim
      · apply False.elim; apply free ie; rw [be,eq]; exact .inr xe
      · apply False.elim; apply free ie; rw [be,eq]; exact .inr ye
    let k : Fin c := ⟨c-2,by omega⟩
    let U := aim c 1 (tail (tail p))
    let D := fun i => if i=i0 then p 3 else if i=k then x else if i=ie then p (c+2) else U i
    have v0 : D i0=p 3 := by simp [D]
    have vk : D k=x := by simp [D,show k≠i0 by intro eq; have := congrArg Fin.val eq; dsimp [k,i0] at this; omega]
    have ve : D ie=p (c+2) := by
      simp [D,show ie≠i0 by intro eq; have := congrArg Fin.val eq; dsimp [ie,i0] at this; omega,
        show ie≠k by intro eq; have := congrArg Fin.val eq; dsimp [ie,k] at this; omega]
    have mv (i) : near G (U i) (D i) := by
      have u : U i = p (i.val+4) := by simp [U,aim,tail,show ¬i.val+2≤1 by omega]
      rw [u]; unfold D
      split
      · subst i; exact flip (h.walk 3)
      split
      · subst i; rw [show k.val+4=c+2 by dsimp [k]; omega]; exact .inr xe.symm
      split
      · subst i; rw [show ie.val+4=c+2+1 by dsimp [ie]; omega]; exact flip (h.walk _)
      exact .inl u.symm
    have lb : ¬ CopsCanWinFrom G c U (p 1) := base'
    obtain ⟨z,az,_,free⟩ := reply lb mv ⟨k,by rw [vk]; exact x1⟩
    apply False.elim
    rcases full _ az with eq|eq|eq|eq
    · apply free k; rw [vk,eq]; exact .inr x0.symm
    · apply free i0; rw [v0,eq]; exact h.walk 2
    · apply free k; rw [vk,eq]; exact .inl rfl
    · apply free ie; rw [ve,eq]; exact .inr ye

  have r2 : ready G c 2 p := by
    refine ⟨B,force,?_⟩
    intro i
    unfold B aim tail
    split <;> exact flip (h.walk _)
  obtain ⟨v,ev⟩ := normal pc h (by omega) hh mx le_rfl (by omega : 2 ≤ c+1) r2
  have nv : ¬ G.Adj v (p 1) := fun a => (by omega : 1≠2) ((ev.2.2 1 le_rfl (by omega)).mp a)
  have fq := saturated bd e.symm x0 y0 ev.1 x1.ne.symm y1.ne.symm ev.2.1.symm xy
    (fun eq => nv (eq ▸ x1)) (fun eq => nv (eq ▸ y1))
  let M (u : ℕ) (i : Fin c) := if i=i0 then v else if i=i1 then p u else B i
  have first (u) : M u i0=v := by simp [M]
  have next (u) : M u i1=p u := by simp [M,show i1≠i0 by simp [i0,i1]]
  have last (u) : M u ie=p (c+2) := by
    rw [show M u ie=B ie by
      simp [M,show ie≠i0 by intro eq; have := congrArg Fin.val eq; dsimp [ie,i0] at this; omega,
        show ie≠i1 by intro eq; have := congrArg Fin.val eq; dsimp [ie,i1] at this; omega],be]
  have mv (i) : near G (B i) (M 3 i) := by
    unfold M
    split
    · subst i; rw [b0]; exact .inr ((ev.2.2 2 (by omega) (by omega)).mpr rfl).symm
    split
    · subst i; rw [b1]; exact flip (h.walk 3)
    exact .inl rfl
  obtain ⟨z,az,lose,free⟩ := reply force mv ⟨i0,by rw [first]; exact ev.1⟩
  have eq : z=p 1 := by
    rcases fq _ az with eq|eq|eq|eq
    · exact eq
    · exfalso; apply free ie; rw [last,eq]; exact .inr xe
    · exfalso; apply free ie; rw [last,eq]; exact .inr ye
    · exfalso; apply free i0; rw [first,eq]; exact .inl rfl
  subst z
  have mv' (i) : near G (M 3 i) (M 2 i) := by
    unfold M
    split
    · exact .inl rfl
    split
    · exact flip (h.walk 2)
    exact .inl rfl
  obtain ⟨u,au,_,clear⟩ := reply lose mv' ⟨i1,by rw [next]; exact e12.symm⟩
  rcases full _ au with eq|eq|eq|eq
  · apply clear i0; rw [first,eq]; exact .inr ev.1.symm
  · apply clear i1; rw [next,eq]; exact .inl rfl
  · apply clear ie; rw [last,eq]; exact .inr xe
  · apply clear ie; rw [last,eq]; exact .inr ye


theorem swapEnd (pc : 3 ≤ c) (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) {x : V} (side : G.Adj x (p 1))
    (clear : ∀ i, 2 ≤ i → i ≤ c+1 → ¬near G x (p i)) :
    Path G (front x (fun i => p (1+i))) m ∨ (c+2 ≤ m ∧ G.Adj x (p (c+2))) := by
  let q := fun i => p (1+i)
  have hq : Path G q (m-1) := h.drop 1
  have miss (i) (pi : 1 ≤ i) (bi : i ≤ c) : ¬near G x (q i) :=
    clear (1+i) (by omega) (by omega)
  rcases hq.push side (by omega : 0 < c) miss with good|⟨i,li,ui,g,gi⟩
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at good
    exact .inl good
  by_cases longer : c+2 ≤ i
  · exact (hh ⟨i+2,by omega,by omega,⟨g⟩⟩).elim
  have ie : i=c+1 := by omega
  subst i

  have last : G.Adj x (p (c+2)) := by
    let a : Fin (c+1+2) := ⟨0,by omega⟩
    let b : Fin (c+1+2) := ⟨c+2,by omega⟩
    have ab : G.Adj (g a) (g b) := by
      rw [g.map_rel_iff,Op606Canonical.cycle_nat]
      exact .inr (.inr (.inl ⟨rfl,rfl,fun eq => by
        have t:=congrArg Fin.val eq; change 0=c+2 at t; omega⟩))
    rw [gi,gi] at ab
    change G.Adj x (p (1+(c+1))) at ab
    rwa [show 1+(c+1)=c+2 by omega] at ab
  exact .inr ⟨by omega,last⟩

def touches (G : SimpleGraph V) (p : ℕ → V) (c j : ℕ) (x : V) :=
  G.Adj x (p 0) ∧ x ≠ p 1 ∧ ∀ i, 2 ≤ i → i ≤ c+1 → (G.Adj x (p i) ↔ i=j)

theorem countTouches [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c)
    (h : Path G p m) (size : c+1 ≤ m) {x : V} (x0 : G.Adj x (p 0)) (x1 : G.Adj x (p 1))
    (clear : ∀ i, 2 ≤ i → i ≤ c+1 → ¬near G x (p i))
    (wit : ∀ j, 2 ≤ j → j ≤ c+1 → ∃ y, touches G p c j y) :
    c+2 ≤ G.degree (p 0) := by
  classical
  have mk (i : Fin c) := wit (i.val+2) (by omega) (by omega)
  choose f hf using mk
  have inj : Function.Injective f := by
    intro i j e
    have ai := ((hf i).2.2 (i.val+2) (by omega) (by omega)).mpr rfl
    rw [e] at ai
    have := ((hf j).2.2 (i.val+2) (by omega) (by omega)).mp ai
    exact Fin.ext (by omega)
  let S := Finset.univ.image f
  have sub : S ⊆ G.neighborFinset (p 0) := by
    intro y mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact (G.mem_neighborFinset _ _).mpr (hf i).1.symm
  have ex : x ∉ S := by
    intro mem
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp mem
    apply clear (i.val+2) (by omega) (by omega)
    rw [← eq]
    exact .inr (((hf i).2.2 _ (by omega) (by omega)).mpr rfl)
  have ep : p 1 ∉ insert x S := by
    intro mem
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp mem).resolve_left x1.ne.symm)
    exact (hf i).2.1 eq
  have b := Finset.card_le_card (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr (h.edge 0 (by omega)))
    (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr x0.symm) sub))
  rw [G.card_neighborFinset_eq_degree,Finset.card_insert_of_notMem ep,Finset.card_insert_of_notMem ex] at b
  simp [S,Finset.card_image_of_injective _ inj] at b
  omega

theorem throughTriangle (pc : 3 ≤ c) (h : Path G p m) (size : c+2 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) [Fintype V] [DecidableRel G.Adj]
    (cap : ∀ v, G.degree v ≤ c+1) (hd : ∀ a b x y z, G.Adj a b → x ≠ y → ¬ G.Adj x y →
      G.Adj x a → G.Adj x b → G.Adj y a → G.Adj y b →
      G.Adj x z → G.Adj y z → z ≠ a → z ≠ b → ¬G.Adj z a → ¬G.Adj z b → G.degree a ≤ 4)
    (old : prior G c p)
    (mx : ∀ u, Path G u (m+1) → ¬flexible G c u)
    {x : V} (x0 : G.Adj x (p 0)) (x1 : G.Adj x (p 1))
    (xe : G.Adj x (p (c+2))) (lj : 2 ≤ j) (uj : j ≤ c+1) (act : offered G p (turnTo c j p x)) :
    ∃ y, touches G p c j y := by
  obtain ⟨C,l,mv⟩ := act
  have tip : turnTo c j p x ⟨0,by omega⟩ = x := by simp [turnTo]
  obtain ⟨y,adj,loss,free⟩ := answer (by omega) l mv (by rw [tip]; exact x0)
  have miss : ¬near G y x := by rw [← tip]; exact free _
  have diff : y≠p 1 := fun eq => miss (.inr (eq.symm ▸ x1.symm))
  have clear (i) (li : 2 ≤ i) (ui : i ≤ c+1) (ne : i≠j) : ¬near G y (p i) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · have b := free ⟨i-1,by omega⟩
      simp only [turnTo,aim] at b
      rwa [if_neg (by omega),if_pos (by omega),Nat.sub_add_cancel (by omega : 1 ≤ i)] at b
    · have b := free ⟨i-2,by omega⟩
      simp only [turnTo,aim] at b
      rwa [if_neg (by omega),if_neg (by omega),Nat.sub_add_cancel (by omega : 2 ≤ i)] at b
  have hit : G.Adj y (p j) := by
    by_contra no
    have all (i) (li : 2 ≤ i) (ui : i ≤ c+1) : ¬near G y (p i) := by
      by_cases eq : i=j
      · subst i
        rintro (eq|e)
        · exact h.far 0 j lj (by omega) (.inr (eq ▸ adj.symm))
        exact no e
      exact clear i li ui eq
    by_cases side : G.Adj y (p 1)
    · rcases swapEnd pc h (by omega) hh side all with good|⟨_,ye⟩
      · let q := front y (fun i => p (1+i))
        have site (i) (li : 1 ≤ i) : q i=p i := by
          obtain _|i := i
          · omega
          change p (1+i)=p (i+1)
          rw [Nat.add_comm]
        have act (k) (kl : 2 ≤ k) (ku : k ≤ c+1) : ready G c k q := by
          refine ⟨_,loss,?_⟩
          intro i
          unfold turnTo aim
          by_cases e : i.val=0
          · rw [if_pos e,if_pos (by omega),site _ (by omega),e]
            exact .inr x1
          rw [if_neg e]
          split_ifs
          · rw [site _ (by omega)]; exact .inl rfl
          · rw [site _ (by omega)]; exact h.walk _
          · rw [site _ (by omega)]; exact flip (h.walk _)
          · rw [site _ (by omega)]; exact .inl rfl
        have n : c+2 ≤ G.degree (q 0) := by
          apply many pc good (by omega) (fun k kl ku => normal pc good (by omega) hh mx kl ku (act k kl ku))
          intro w ew
          have notExit (i) (li : 2 ≤ i) (u : i ≤ c+1) : ¬exitAt G q c i (p 0) := by
            intro wt
            have := (wt.2.2 1 le_rfl (by omega)).mp (h.edge 0 (by omega))
            omega
          refine ⟨p 0,adj.symm,(h.edge 0 (by omega)).ne,?_,fun i li ui _ => notExit i li ui⟩
          intro eq
          exact notExit 3 (by omega) (by omega) (eq.symm ▸ ew)
        have := cap (q 0)
        omega
      have e := h.edge 0 (by omega)
      have ne : x ≠ y := fun eq => miss (.inl eq.symm)
      have nm : ¬G.Adj x y := fun a => miss (.inr a.symm)
      have a := h.far 0 (c+2) (by omega) size
      have b := h.far 1 (c+2) (by omega) size
      have bd := hd _ _ _ _ _ e ne nm x0 x1 adj side xe ye
        (fun eq => a (.inl eq.symm)) (fun eq => b (.inl eq.symm))
        (fun g => a (.inr g.symm)) (fun g => b (.inr g.symm))
      have bd' := hd _ _ _ _ _ e.symm ne nm x1 x0 side adj xe ye
        (fun eq => b (.inl eq.symm)) (fun eq => a (.inl eq.symm))
        (fun g => b (.inr g.symm)) (fun g => a (.inr g.symm))
      exact forbid pc h size hh mx bd bd' old x0 x1 xe adj side ye ne
    have full (i) (li : 1 ≤ i) (ui : i ≤ c+1) : ¬near G y (p i) := by
      by_cases eq : i=1
      · subst i; exact fun e => side (e.resolve_left diff)
      exact all i (by omega) ui
    rcases h.push adj (by omega : 0 < c+1) full with path|⟨i,ii,_,f,_⟩
    · apply mx _ path
      apply extend pc h.walk (by omega : 1 ≤ j) uj loss (by intros; omega)
      intro i
      unfold turnTo
      split
      · exact .inr ⟨by assumption,lj,x0,x1⟩
      exact .inl rfl
    · exact hh ⟨i+2,by omega,by omega,⟨f⟩⟩
  refine ⟨y,adj,diff,fun i li ui => ⟨fun a => ?_,fun eq => eq.symm ▸ hit⟩⟩
  exact Classical.byContradiction fun ne => clear i li ui ne (.inr a)


theorem demand (pc : 3 ≤ c) (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    [Fintype V] [DecidableRel G.Adj] (hd : ∀ a b x y z, G.Adj a b → x ≠ y → ¬ G.Adj x y →
      G.Adj x a → G.Adj x b → G.Adj y a → G.Adj y b →
      G.Adj x z → G.Adj y z → z ≠ a → z ≠ b → ¬G.Adj z a → ¬G.Adj z b → G.degree a ≤ 4)
    (cap : ∀ v, G.degree v ≤ c+1) (r : flexible G c p) (mx : ∀ u, Path G u (m+1) → ¬flexible G c u) :
    ∃ y, c+2 ≤ G.degree y := by
  obtain ⟨C,l,mv⟩ := r.2.1
  let B := fun i : Fin c => p (i.val+2)
  obtain ⟨x,hx,lose⟩ : ∃ x, (x=p 0 ∨ G.Adj (p 0) x) ∧ ¬CopsCanWinFrom G c B x := by
    by_contra! win
    exact l (.step _ _ B (fun i => (mv i).imp_left Eq.symm) win)
  rcases hx with eq|e
  · subst x; exact ⟨p 0,aligned pc h size hh mx lose⟩
  have clear (i : ℕ) (pi : 2 ≤ i) (bi : i ≤ c+1) : ¬near G x (p i) := by
    intro edge
    apply lose
    apply Op606Rotation.covered_win
    refine ⟨⟨i-2,by omega⟩,?_⟩
    change near G (p (i-2+2)) x
    rw [Nat.sub_add_cancel pi]
    exact flip edge
  have side : G.Adj x (p 1) := by
    by_contra miss
    have all (i) (pi : 1 ≤ i) (bi : i ≤ c+1) : ¬near G x (p i) := by
      by_cases eq : i=1
      · subst i
        rintro (eq|e')
        · exact clear 2 le_rfl (by omega) (.inr (eq.symm ▸ h.edge 1 (by omega)))
        · exact miss e'
      exact clear i (by omega) bi
    rcases h.push e.symm (by omega : 0 < c+1) all with good|⟨i,ii,_,f,_⟩
    · apply mx _ good
      apply extend pc h.walk le_rfl (by omega : 1 ≤ c+1) lose (fun _ => r.1.start)
      intro i
      left
      rw [aim,if_neg (by omega)]
    · exact hh ⟨i+2,by omega,by omega,⟨f⟩⟩
  let q := fun i => p (1+i)
  rcases swapEnd pc h size hh side clear with good|⟨sz,last⟩
  · refine ⟨front x q 0,aligned pc good size hh mx ?_⟩
    have same : (fun k : Fin c => front x q (k.val+2)) = B := by
      funext k
      change p (1+(k.val+1)) = p (k.val+2)
      congr 1; omega
    rw [same]
    exact lose
  refine ⟨p 0,countTouches pc h size e.symm side clear ?_⟩
  intro j lj uj
  rcases r.2.2 j lj uj with act|act
  · obtain ⟨y,a,d,w⟩ := normal pc h size hh mx lj uj act
    exact ⟨y,a,d,fun i li ui => w i (by omega) ui⟩
  exact throughTriangle pc h sz hh cap hd r.1 mx e.symm side last lj uj (act x last)

end LongHoleHistory

theorem long_hole_cop_bound_of_degree_and_common_neighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (t : ℕ) (ht : 7 ≤ t)
    (hh : ¬HasHoleOfLengthAtLeast G t) (hd : ∀ a b x y z, G.Adj a b → x ≠ y → ¬ G.Adj x y →
      G.Adj x a → G.Adj x b → G.Adj y a → G.Adj y b →
      G.Adj x z → G.Adj y z → z ≠ a → z ≠ b → ¬G.Adj z a → ¬G.Adj z b → G.degree a ≤ 4)
    (cap : ∀ v, G.degree v ≤ t-3) : HasCopWinStrategy G (t-4) := by
  classical
  obtain ⟨c,rfl⟩ : ∃ c, t=c+4 := ⟨t-4,by omega⟩
  rw [Nat.add_sub_cancel]
  have pc : 3 ≤ c := by omega
  by_contra hl
  let S := (Finset.range (Fintype.card V)).filter fun m => c+1 ≤ m ∧
    ∃ p, LongHolePair.Path G p m ∧ LongHoleHistory.flexible G c p
  have ne : S.Nonempty := by
    obtain ⟨f,l,_⟩ := long_hole_two_consecutive_losses G hc c (by omega) hh hl
    let p := fun i => f ⟨min i (c+1),by omega⟩
    have atSite (i : ℕ) (b : i ≤ c+1) : p i=f ⟨i,by omega⟩ :=
      congrArg f (Fin.ext (min_eq_left b))
    have edge (i : ℕ) (hi : i < c+1) : G.Adj (p i) (p (i+1)) := by
      rw [atSite i (by omega),atSite (i+1) hi,f.map_rel_iff,Op606Canonical.cycle_nat]
      exact .inl rfl
    have walk : LongHoleTrace.line G p := by
      intro i
      by_cases hi : i < c+1
      · exact .inr (edge i hi)
      · exact .inl (congrArg f (Fin.ext (by dsimp; omega)))
    have far (i a : ℕ) (ia : i+2 ≤ a) (ac : a ≤ c+1) : ¬LongHoleTrace.near G (p i) (p a) := by
      rw [atSite i (by omega),atSite a ac]
      rintro (e|e)
      · have b := congrArg Fin.val (f.injective e)
        dsimp only at b
        omega
      · rw [f.map_rel_iff,Op606Canonical.cycle_nat] at e
        simp only [Ne, Fin.ext_iff] at e
        omega
    have hp : LongHolePair.Path G p (c+1) := ⟨walk,edge,far⟩
    refine ⟨c+1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.bound,le_rfl,p,hp,LongHoleHistory.canonical walk ?_⟩⟩
    have eq : (fun i : Fin c => p (i.val+2)) = (fun i => f ⟨2+i.val,by omega⟩) := by
      funext i
      rw [atSite _ (by omega)]
      exact congrArg f (Fin.ext (by dsimp; omega))
    rwa [eq,atSite 0 (by omega)]
  
  let m := S.max' ne
  obtain ⟨_,size,p,h,r⟩ := Finset.mem_filter.mp (show m ∈ S from S.max'_mem ne)
  have mx (u) (hu : LongHolePair.Path G u (m+1)) : ¬LongHoleHistory.flexible G c u := by
    intro ru
    have mem : m+1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.bound,by omega,u,hu,ru⟩
    exact (Nat.not_succ_le_self m) (Finset.le_max' S _ mem)
  have dmax (z) : G.degree z ≤ c+1 := by have := cap z; omega
  obtain ⟨y,d⟩ := LongHoleHistory.demand pc h size hh hd dmax r mx
  have := cap y
  omega
