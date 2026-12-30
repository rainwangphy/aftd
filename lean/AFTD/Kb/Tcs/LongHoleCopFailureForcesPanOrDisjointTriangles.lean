import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_cop_failure_forces_pan_or_disjoint_triangles

Topic: graphs   Node: 9e63a4e0e1cb

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 bounds the cop number by the number of hole lengths plus one. Uses the pursuit method of AFTD OP-606.

Let c be at least three. Suppose a finite connected simple graph G has no induced cycle of length at least c+4, and c cops have no winning strategy on G. One of the following holds. There is an induced cycle of length c+3, labeled 0 through c+2 in cyclic order, and a vertex z outside this cycle adjacent on it only to vertex 0. There is a position of the c cops from which they cannot force capture of the robber at z, with the cops to move, such that the cops can move in one turn to cycle vertices 1 through c, one cop on each, allowing any cop to stay. Alternatively some induced cycle of length c+3 contains two vertex-disjoint edges, each having a common neighbor of its endpoints outside the cycle, with the two outside vertices distinct. Extra edges are permitted between the triangles and from the outside vertices to the cycle.
-/

namespace LongHoleFork
open LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c i j : ℕ} {x : V}
set_option maxHeartbeats 1600000

def consecutive (c i j : ℕ) : Prop :=
  i+1=j ∨ j+1=i ∨ i=0 ∧ j=c+2 ∨ j=0 ∧ i=c+2

def Ring (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) : Prop :=
  ∀ i j, i ≤ c+2 → j ≤ c+2 →
    (p i = p j ↔ i=j) ∧ (G.Adj (p i) (p j) ↔ consecutive c i j)

def Loss (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) : Prop :=
  ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0)

def Pair (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) : Prop :=
  Ring G c p ∧ Loss G c p ∧ ¬CopsCanWinFrom G c (fun i => p (i.val+3)) (p 1)

def Apex (G : SimpleGraph V) (a b : V) : Prop := ∃ x, G.Adj x a ∧ G.Adj x b

def Two (G : SimpleGraph V) (h : ℕ) : Prop :=
  ∃ (f : SimpleGraph.cycleGraph h ↪g G) (a b d e : Fin h) (x y : V),
    a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ G.Adj (f a) (f b) ∧ G.Adj (f d) (f e) ∧
    x ≠ y ∧ (∀ i, x ≠ f i ∧ y ≠ f i) ∧ G.Adj x (f a) ∧ G.Adj x (f b) ∧
    G.Adj y (f d) ∧ G.Adj y (f e)

theorem Ring.embed (r : Ring G c p) :
    ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, ∀ i, f i = p i.val := by
  refine ⟨{toFun := fun i => p i.val, inj' := ?_, map_rel_iff' := ?_},fun _ => rfl⟩
  · intro i j h
    exact Fin.ext ((r i.val j.val (by omega) (by omega)).1.mp h)
  · intro i j
    change G.Adj (p i.val) (p j.val) ↔ _
    rw [(r i.val j.val (by omega) (by omega)).2,Op606Canonical.cycle_nat]
    simp only [Ne,Fin.ext_iff,consecutive]
    omega

def Live (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ (f : SimpleGraph.cycleGraph (c+3) ↪g G) (z : V) (C : Fin c → V),
      (∀ i, z ≠ f i ∧ (G.Adj z (f i) ↔ i.val=0)) ∧ ¬CopsCanWinFrom G c C z ∧
      ∀ i, C i = f ⟨i.val+1,by omega⟩ ∨ G.Adj (C i) (f ⟨i.val+1,by omega⟩)

def view (c k i : ℕ) :=
  if k=0 then i else if k=1 then (if i=c+2 then 0 else i+1)
  else if k=c+1 then (if i=c+2 then i else c+1-i) else (if i=0 then c+2 else i-1)

theorem Ring.relabel (r : Ring G c p) (k : ℕ) : Ring G c (fun i => p (view c k i)) := by
  intro i j li lj
  have sz (u) (hu : u ≤ c+2) : view c k u ≤ c+2 := by
    unfold view
    split_ifs <;> omega
  dsimp only
  have t := r _ _ (sz i li) (sz j lj)
  rw [t.1,t.2]
  simp only [consecutive,view]
  split_ifs <;> (try contradiction) <;> (try simp) <;> omega

theorem Ring.noSingle (r : Ring G c p) (np : ¬Live G c) {C : Fin c → V}
    (slot : i=0 ∨ i=1 ∨ i=c+1 ∨ i=c+2) (e : G.Adj x (p i))
    (l : ¬CopsCanWinFrom G c C x) (mv : ∀ j, near G (C j) (p (view c i (j.val+1))))
    (free : ∀ j, j ≤ c+2 → i≠j → ¬near G x (p j)) : False := by
  have s := r.relabel i
  obtain ⟨f,hf⟩ := s.embed
  apply np
  refine ⟨f,x,C,?_,l,?_⟩
  · intro j
    rw [hf]
    have first : view c i 0=i := by unfold view; split_ifs <;> (try contradiction) <;> (try simp) <;> omega
    by_cases z : j.val=0
    · rw [z,first]
      exact ⟨e.ne,iff_of_true e rfl⟩
    have ne : i ≠ view c i j.val := by
      intro eq
      have bad := (s 0 j.val (by omega) (by omega)).1.mp
      exact z (bad (congrArg p (first.trans eq))).symm
    have u : view c i j.val ≤ c+2 := by unfold view; split_ifs <;> omega
    have m := free _ u ne
    exact ⟨fun a => m (.inl a), iff_of_false (fun a => m (.inr a)) z⟩
  · intro i
    rw [hf]
    exact mv i

def changeAt (p : ℕ → V) (k : ℕ) (x : V) (i : ℕ) := if i=k then x else p i

theorem Ring.swap (r : Ring G c p) {k : ℕ}
    (fresh : ∀ i, i ≤ c+2 → i≠k → x ≠ p i ∧ (G.Adj x (p i) ↔ consecutive c k i)) :
    Ring G c (changeAt p k x) := by
  intro i j li lj
  unfold changeAt
  split_ifs with u v
  · subst i; subst j; simp [consecutive]; omega
  · subst i
    exact ⟨iff_of_false (fresh j lj v).1 (Ne.symm v),(fresh j lj v).2⟩
  · subst j
    rw [G.adj_comm,(fresh i li u).2]
    exact ⟨iff_of_false (fresh i li u).1.symm u,by unfold consecutive; omega⟩
  · exact r i j li lj

theorem Ring.rotate (r : Ring G c p) :
    Ring G c (front (p (c+2)) p) := by
  rintro (_|i) (_|j) li lj
  · simp [consecutive]
  · have t := r (c+2) j le_rfl (by omega)
    change (p (c+2) = p j ↔ _) ∧ (G.Adj (p (c+2)) (p j) ↔ _)
    rw [t.1,t.2]
    unfold consecutive; omega
  · have t := r i (c+2) (by omega) le_rfl
    change (p i = p (c+2) ↔ _) ∧ (G.Adj (p i) (p (c+2)) ↔ _)
    rw [t.1,t.2]
    unfold consecutive; omega
  · have t := r i j (by omega) (by omega)
    change (p i = p j ↔ _) ∧ (G.Adj (p i) (p j) ↔ _)
    rw [t.1,t.2]
    unfold consecutive; omega

theorem Ring.farApex (r : Ring G c p) (pc : 3 ≤ c)
    (ii : i ≤ c+2) (jj : j ≤ c+2) (e : consecutive c i j)
    (a : G.Adj x (p i)) (b : G.Adj x (p j)) (k : ℕ) (kk : k ≤ c+2) :
    x ≠ p k := by
  intro eq
  subst x
  have u := (r k i kk ii).2.mp a
  have v := (r k j kk jj).2.mp b
  unfold consecutive at *
  omega

def Witness (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) : Prop :=
  ∃ z, G.Adj z (p (c+2)) ∧ (G.Adj z (p 0) ∨ G.Adj z (p (c+1))) ∧
    ¬G.Adj z (p 1) ∧ ¬G.Adj z (p 3)

theorem Ring.disjoint (r : Ring G c p) (pc : 3 ≤ c) (w : Witness G c p)
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 2) (v : Apex G (p i) (p (i+1))) :
    Two G (c+3) := by
  obtain ⟨x,e,a,b,d⟩ := w
  obtain ⟨y,s,t⟩ := v
  obtain ⟨j,l,h⟩ : ∃ j : ℕ, (j=0 ∨ j=c+1) ∧ G.Adj x (p j) := by
    rcases a with u|u
    · exact ⟨0,.inl rfl,u⟩
    exact ⟨c+1,.inr rfl,u⟩
  have qj : consecutive c (c+2) j := by unfold consecutive; omega
  have ii : consecutive c i (i+1) := .inl rfl
  obtain ⟨f,hf⟩ := r.embed
  refine ⟨f,⟨c+2,by omega⟩,⟨j,by omega⟩,⟨i,by omega⟩,⟨i+1,by omega⟩,x,y,?_⟩
  simp only [hf, Ne, Fin.ext_iff]
  refine ⟨by omega,by omega,by omega,by omega, (r _ _ le_rfl (by omega)).2.mpr qj,
    (r _ _ (by omega) (by omega)).2.mpr ii,?_,?_,e,h,s,t⟩
  · intro same
    subst y
    rcases (by omega : i=1 ∨ i=2) with rfl|rfl
    · exact b s
    exact d t
  · intro k
    exact ⟨r.farApex pc le_rfl (by omega) qj e h _ (by omega),
      r.farApex pc (by omega) (by omega) ii s t _ (by omega)⟩

theorem shift (r : Ring G c p) (pc : 3 ≤ c) (l : Loss G c p) :
    ∃ x y, G.Adj x (p 0) ∧ (¬CopsCanWinFrom G c (aim c 2 p) x) ∧
    (∀ j, 1 ≤ j → j ≤ c+1 → j≠2 → ¬near G x (p j)) ∧
    near G y x ∧ (∀ j, 1 ≤ j → j ≤ c → ¬near G y (p j)) ∧
    ¬CopsCanWinFrom G c (fun i => p (i.val+1)) y := by
  let B := aim c 2 p
  have mv (i : Fin c) : near G (p (i.val+2)) (B i) := by
    unfold B aim
    split
    · exact .inr ((r _ _ (by omega) (by omega)).2.mpr (.inr (.inl rfl)))
    exact .inl rfl
  have hit : G.Adj (B ⟨0,by omega⟩) (p 0) :=
    (r 1 0 (by omega) (by omega)).2.mpr (.inr (.inl rfl))
  obtain ⟨x,ex,lose,free⟩ := answer (by omega) l mv hit
  let D (i : Fin c) := p (i.val+1)
  have step (i : Fin c) : D i = B i ∨ G.Adj (B i) (D i) := by
    unfold D B aim
    split
    · exact .inl rfl
    exact .inr ((r _ _ (by omega) (by omega)).2.mpr (.inr (.inl rfl)))
  obtain ⟨y,hy,last⟩ : ∃ y, near G y x ∧ ¬CopsCanWinFrom G c D y := by
    by_contra! win
    exact lose (.step _ _ _ step (fun z a => win z (a.imp_right SimpleGraph.Adj.symm)))
  refine ⟨x,y,ex,lose,?_,hy,?_,last⟩
  · intro j lj uj neq
    by_cases eq : j=1
    · subst j; exact free ⟨0,by omega⟩
    have t := free ⟨j-2,by omega⟩
    simp only [B,aim,if_neg (by omega : ¬j ≤ 2),Nat.sub_add_cancel (by omega : 2 ≤ j)] at t
    exact t
  · intro j lj uj e
    apply last
    apply Op606Rotation.covered_win
    refine ⟨⟨j-1,by omega⟩,flip ?_⟩
    simpa [D,Nat.sub_add_cancel lj] using e

theorem step (r : Ring G c p) (pc : 3 ≤ c) (l : Loss G c p) (np : ¬Live G c) :
    Witness G c p ∨ ∃ y, Ring G c (changeAt p (c+2) y) ∧
      Witness G c (changeAt p (c+2) y) ∧
      ¬CopsCanWinFrom G c (fun i => p (i.val+1)) y ∧ Apex G (p 0) y := by
  obtain ⟨x,y,ex,lx,free,m,safe,lose⟩ := shift r pc l
  have xq : x ≠ p (c+2) := by
    intro eq
    apply free (c+1) (by omega) le_rfl (by omega)
    rw [eq]
    exact .inr ((r _ _ (by omega) (by omega)).2.mpr (.inr (.inl rfl)))
  by_cases eq : G.Adj x (p (c+2))
  · exact .inl ⟨x,eq,.inl ex,fun e => free 1 le_rfl (by omega) (by omega) (.inr e),
      fun e => free 3 (by omega) (by omega) (by omega) (.inr e)⟩
  have xm : ¬near G x (p (c+2)) := fun a => eq (a.resolve_left xq)
  have x2 : x ≠ p 2 := by
    intro t
    have a := (r 2 0 (by omega) (by omega)).2.mp (t ▸ ex)
    unfold consecutive at a
    omega
  have a2 : G.Adj x (p 2) := by
    by_contra b
    apply r.noSingle np (.inl rfl) ex lx
    · intro j
      change near G (aim c 2 p j) (p (j.val+1))
      unfold aim
      split
      · exact .inl rfl
      · exact .inr ((r _ _ (by omega) (by omega)).2.mpr (.inr (.inl rfl)))
    intro i hi ne
    by_cases q : i=c+2
    · exact q.symm ▸ xm
    by_cases d : i=2
    · subst i; exact fun a => b (a.resolve_left x2)
    exact free i (by omega) (by omega) d
  have alt : Ring G c (changeAt p 1 x) := by
    apply r.swap
    intro i hi ni
    unfold consecutive
    by_cases z : i=0
    · subst i; exact ⟨ex.ne,iff_of_true ex (by omega)⟩
    by_cases d : i=2
    · subst i; exact ⟨x2,iff_of_true a2 (by omega)⟩
    have no : ¬near G x (p i) := by
      by_cases q : i=c+2
      · subst i; exact xm
      exact free i (by omega) (by omega) d
    exact ⟨fun a => no (.inl a),iff_of_false (fun a => no (.inr a)) (by omega)⟩
  have yx : G.Adj y x :=
    m.resolve_left (fun e => safe 2 (by omega) (by omega) (.inr (e.symm ▸ a2)))
  have yz : y ≠ p 0 := by
    intro e
    apply safe 1 le_rfl (by omega)
    rw [e]; exact .inr ((r _ _ (by omega) (by omega)).2.mpr (.inl rfl))
  have yb : y ≠ p (c+1) := by
    intro e
    apply safe c (by omega) le_rfl
    rw [e]; exact .inr ((r _ _ (by omega) (by omega)).2.mpr (.inr (.inl rfl)))
  have yq : y ≠ p (c+2) := fun e => xm (.inr (e ▸ yx.symm))
  have edge : G.Adj y (p 0) ∨ G.Adj y (p (c+1)) := by
    by_contra! b
    have clear (i) (hi : i ≤ c+1) : ¬near G y (p i) := by
      by_cases z : i=0
      · subst i; exact fun a => b.1 (a.resolve_left yz)
      by_cases d : i=c+1
      · subst i; exact fun a => b.2 (a.resolve_left yb)
      exact safe i (by omega) (by omega)
    by_cases q : G.Adj y (p (c+2))
    · apply r.noSingle np (by omega) q lose _ (fun i hi ne => clear i (by omega))
      intro j
      apply Or.inr
      apply (r _ _ (by omega) (by unfold view; split_ifs <;> omega)).2.mpr
      unfold consecutive view
      split_ifs <;> (try contradiction) <;> (try simp) <;> omega
    apply alt.noSingle np (.inr (.inl rfl)) (show G.Adj y (changeAt p 1 x 1) from yx) lose
    · intro j
      have eq : view c 1 (j.val+1) = j.val+2 := by unfold view; split_ifs <;> (try contradiction) <;> (try simp) <;> omega
      rw [eq,changeAt,if_neg (by omega)]
      exact .inr ((r _ _ (by omega) (by omega)).2.mpr (.inl rfl))
    intro i hi ne
    rw [changeAt,if_neg (Ne.symm ne)]
    by_cases d : i=c+2
    · subst i; exact fun a => q (a.resolve_left yq)
    exact clear i (by omega)
  by_cases q : G.Adj y (p (c+2))
  · exact .inl ⟨y,q,edge,fun e => safe 1 le_rfl (by omega) (.inr e),
      fun e => safe 3 (by omega) (by omega) (.inr e)⟩
  have yz' : G.Adj y (p 0) := by
    by_contra no
    have rev : ¬CopsCanWinFrom G c (fun i => p ((Fin.revPerm i).val+1)) y := by
      intro win
      have t := Op606Triangle.reindex (Fin.revPerm (n:=c)).symm win
      simp only [Equiv.apply_symm_apply] at t
      exact lose t
    apply r.noSingle np (by omega) (edge.resolve_left no) rev
    · intro j
      left
      apply congrArg p
      simp only [Fin.revPerm_apply,Fin.val_rev,view]
      split_ifs <;> (try contradiction) <;> (try simp) <;> omega
    intro i hi ni
    by_cases z : i=0
    · subst i; exact fun a => no (a.resolve_left yz)
    by_cases d : i=c+2
    · subst i; exact fun a => q (a.resolve_left yq)
    exact safe i (by omega) (by omega)
  have yb' : G.Adj y (p (c+1)) := by
    by_contra no
    apply r.noSingle np (.inl rfl) yz' lose (fun _ => .inl rfl)
    intro i hi ni
    by_cases z : i=c+1
    · subst i; exact fun a => no (a.resolve_left yb)
    by_cases d : i=c+2
    · subst i; exact fun a => q (a.resolve_left yq)
    exact safe i (by omega) (by omega)
  refine .inr ⟨y,r.swap ?_,?_,lose,x,ex,yx.symm⟩
  · intro i hi ni
    unfold consecutive
    by_cases z : i=0
    · subst i; exact ⟨yz,iff_of_true yz' (by omega)⟩
    by_cases d : i=c+1
    · subst i; exact ⟨yb,iff_of_true yb' (by omega)⟩
    have no := safe i (by omega) (by omega)
    exact ⟨fun a => no (.inl a),iff_of_false (fun a => no (.inr a)) (by omega)⟩
  · unfold Witness
    simp only [changeAt,if_pos rfl,if_neg (by omega : 0≠c+2),if_neg (by omega : 1≠c+2),
      if_neg (by omega : 3≠c+2),if_neg (by omega : c+1≠c+2)]
    exact ⟨x,yx.symm,.inl ex,fun e => free 1 le_rfl (by omega) (by omega) (.inr e),
      fun e => free 3 (by omega) (by omega) (by omega) (.inr e)⟩

theorem clear (r : Ring G c p) (pc : 3 ≤ c) (l : Loss G c p)
    (np : ¬Live G c) (nt : ¬Two G (c+3)) (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 2) :
    ¬Apex G (p i) (p (i+1)) := by
  intro hit
  apply nt
  rcases step r pc l np with w|⟨y,s,w,_⟩
  · exact r.disjoint pc w i lo hi hit
  apply s.disjoint pc w i lo hi
  rwa [changeAt,changeAt,if_neg (by omega),if_neg (by omega)]

def back (c i : ℕ) := if i ≤ 1 then 1-i else c+4-i

theorem Pair.reverse (a : Pair G c p) (pc : 3 ≤ c) :
    Pair G c (fun i => p (back c i)) := by
  have b (i) (li : i ≤ c+2) : back c i ≤ c+2 := by unfold back; split <;> omega
  refine ⟨?_,?_,?_⟩
  · intro i j li lj
    dsimp only
    have rel := a.1 _ _ (b i li) (b j lj)
    rw [rel.1,rel.2]
    unfold consecutive back
    split_ifs <;> omega
  · intro win
    have t := Op606Triangle.reindex (Fin.revPerm (n:=c)) win
    apply a.2.2
    have eq : (fun i : Fin c => p (back c ((Fin.revPerm i).val+2))) =
        fun i => p (i.val+3) := by
      funext i
      apply congrArg p
      simp only [Fin.revPerm_apply,Fin.val_rev,back]
      split <;> omega
    rw [eq] at t
    exact t
  · intro win
    have t := Op606Triangle.reindex (Fin.revPerm (n:=c)) win
    apply a.2.1
    have eq : (fun i : Fin c => p (back c ((Fin.revPerm i).val+3))) =
        fun i => p (i.val+2) := by
      funext i
      apply congrArg p
      simp only [Fin.revPerm_apply,Fin.val_rev,back]
      split <;> omega
    rw [eq] at t
    exact t

theorem advance (a : Pair G c p) (pc : 3 ≤ c) (np : ¬Live G c)
    (nt : ¬Two G (c+3)) :
    ∃ y, Pair G c (front y p) ∧ Apex G (p 0) y := by
  rcases step a.1 pc a.2.1 np with ⟨x,e,h,_⟩|⟨y,s,_,l,t⟩
  · have b := a.reverse pc
    exfalso
    rcases h with u|u
    · apply clear b.1 pc b.2.1 np nt 1 le_rfl (by omega)
      have h₂ : back c (1+1)=c+2 := by unfold back; split <;> omega
      rw [h₂]
      exact ⟨x,u,e⟩
    · apply clear b.1 pc b.2.1 np nt 2 (by omega) le_rfl
      have h₂ : back c 2=c+2 := by unfold back; split <;> omega
      have h₃ : back c (2+1)=c+1 := by unfold back; split <;> omega
      rw [h₂,h₃]
      exact ⟨x,e,u⟩
  refine ⟨y,⟨?_,l,a.2.1⟩,t⟩
  have good (i) (li : i ≤ c+2) :
      front y p i = front (changeAt p (c+2) y (c+2)) (changeAt p (c+2) y) i := by
    cases i with
    | zero => exact (if_pos rfl).symm
    | succ i => exact (if_neg (by omega : i≠c+2)).symm
  intro i j li lj
  rw [good i li,good j lj]
  exact s.rotate i j li lj

theorem startPair (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (a : ¬CopsCanWinFrom G c (fun i => f ⟨2+i.val,by omega⟩) (f ⟨0,by omega⟩))
    (b : ¬CopsCanWinFrom G c (fun i => f ⟨3+i.val,by omega⟩) (f ⟨1,by omega⟩)) :
    ∃ p : ℕ → V, Pair G c p := by
  let p (i : ℕ) := f ⟨if i≤c+2 then i else 0, by split <;> omega⟩
  refine ⟨p,?_,?_,?_⟩
  · intro i j li lj
    simp only [p,if_pos li,if_pos lj,f.injective.eq_iff,f.map_rel_iff,Op606Canonical.cycle_nat,
      Ne,Fin.ext_iff,consecutive]
    simp <;> omega
  · have eq : (fun i : Fin c => p (i.val+2)) = (fun i => f ⟨2+i.val,by omega⟩) := by
      funext i
      unfold p
      apply congrArg f
      apply Fin.ext
      simp only [if_pos (by omega : i.val+2 ≤ c+2)]
      omega
    unfold Loss
    rw [eq]
    exact a
  · have eq : (fun i : Fin c => p (i.val+3)) = (fun i => f ⟨3+i.val,by omega⟩) := by
      funext i
      unfold p
      apply congrArg f
      apply Fin.ext
      simp only [if_pos (by omega : i.val+3 ≤ c+2)]
      omega
    rw [eq]
    exact b

end LongHoleFork

theorem long_hole_cop_failure_forces_pan_or_disjoint_triangles {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c) :
    (∃ (f : SimpleGraph.cycleGraph (c+3) ↪g G) (z : V) (C : Fin c → V),
      (∀ i, z ≠ f i ∧ (G.Adj z (f i) ↔ i.val=0)) ∧ ¬CopsCanWinFrom G c C z ∧
      ∀ i, C i = f ⟨i.val+1,by omega⟩ ∨ G.Adj (C i) (f ⟨i.val+1,by omega⟩)) ∨
    (∃ (f : SimpleGraph.cycleGraph (c+3) ↪g G) (a b d e : Fin (c+3)) (x y : V),
      a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ G.Adj (f a) (f b) ∧ G.Adj (f d) (f e) ∧
      x ≠ y ∧ (∀ i, x ≠ f i ∧ y ≠ f i) ∧ G.Adj x (f a) ∧ G.Adj x (f b) ∧
      G.Adj y (f d) ∧ G.Adj y (f e)) := by
  by_cases np : LongHoleFork.Live G c
  · exact .inl np
  right
  change LongHoleFork.Two G (c+3)
  by_contra nt
  obtain ⟨f,l,r⟩ := long_hole_two_consecutive_losses G hc c (by omega) hh hl
  obtain ⟨p,a⟩ := LongHoleFork.startPair f l r
  obtain ⟨x,b,u,v,w⟩ := LongHoleFork.advance a pc np nt
  obtain ⟨y,d,_⟩ := LongHoleFork.advance b pc np nt
  exact LongHoleFork.clear d.1 pc d.2.1 np nt 1 le_rfl (by omega) ⟨u,w,v⟩
