import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard

/-!
# long_hole_cop_failure_forces_overlapping_cycles

Topic: graphs   Node: 8767bdf284c2

Provenance: original. Related work: Partial answer to OP-4150. Theorem 0.1 of arXiv:2001.00477 gives t−3 cops, and Conjecture 0.1 asks for t−4. Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 gives the bound when any length from 4 through t−1 is absent. This argument uses the AFTD OP-606 pursuit method.

Let G be a finite connected simple graph with no induced cycle of length at least c+4. If c cops have no winning strategy and 2 ≤ j ≤ c, then there are induced cycles f of length j+2 and g of some length n with c+4−j ≤ n ≤ c+3. Numbering both from zero, for some k with k+2<n the vertices g(k), g(k+1) equal f(0), f(j+1), respectively, and g(k+2) is distinct from and nonadjacent to f(j).
-/

namespace LongHolePair
open LongHoleTrace
variable {V : Type*} {G : SimpleGraph V} {m j c : ℕ} {p : ℕ → V}
set_option maxHeartbeats 2400000

structure Path (G : SimpleGraph V) (p : ℕ → V) (m : ℕ) : Prop where
  walk : line G p
  edge : ∀ i < m, G.Adj (p i) (p (i+1))
  far : ∀ i l, i+2 ≤ l → l ≤ m → ¬near G (p i) (p l)

def front (x : V) (p : ℕ → V) : ℕ → V := fun i => Nat.casesOn i x p

theorem frontLine {x : V} (e : G.Adj x (p 0)) (w : line G p) : line G (front x p) := by
  rintro (_|i)
  · exact .inr e
  · exact w i

theorem Path.bound [Fintype V] (h : Path G p m) : m < Fintype.card V := by
  have ne (i l : ℕ) (il : i < l) (lm : l ≤ m) : p i≠p l := by
    by_cases d : i+1=l
    · subst l
      exact (h.edge i (by omega)).ne
    exact fun e => h.far i l (by omega) lm (.inl e)
  have inj : Function.Injective (fun i : Fin (m+1) => p i.val) := by
    intro a b e
    rcases lt_trichotomy a.val b.val with ab|ab|ab
    · exact (ne _ _ ab (by omega) e).elim
    · exact Fin.ext ab
    · exact (ne _ _ ab (by omega) e.symm).elim
  change m+1 ≤ Fintype.card V
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem Path.drop (h : Path G p m) (j : ℕ) : Path G (fun i => p (j+i)) (m-j) := by
  constructor
  · intro i
    dsimp only
    rw [← Nat.add_assoc]
    exact h.walk _
  · intro i hi
    rw [← Nat.add_assoc]
    exact h.edge _ (by omega)
  · exact fun i l e b => h.far _ _ (by omega) (by omega)

theorem Path.loop (h : Path G p m) {x : V} (adj : G.Adj x (p 0))
    {b : ℕ} (lo : 2 ≤ b) (hi : b ≤ m) (ex : G.Adj x (p b))
    (blank : ∀ i, 1 ≤ i → i < b → ¬near G x (p i)) :
    ∃ f : SimpleGraph.cycleGraph (b+2) ↪g G, ∀ i, f i = front x p i.val := by
  have clean (i l : ℕ) (il : i+2 ≤ l) (bd : l ≤ b+1) (lt : l < i+(b+1)) :
      ¬near G (front x p (0+i)) (front x p (0+l)) := by
    rw [Nat.zero_add,Nat.zero_add]
    cases l with
    | zero => omega
    | succ l =>
      cases i with
      | zero => exact blank l (by omega) (by omega)
      | succ i => exact h.far i l (by omega) (by omega)
  obtain ⟨f,hf⟩ := LongHoleTrace.close (a:=0) (g:=b+1) (frontLine adj h.walk)
    (by omega) (by rw [Nat.zero_add]; exact .inr ex) clean
  exact ⟨f,fun i => by rw [hf,Nat.zero_add]⟩

theorem Path.push (h : Path G p m) {x : V} (adj : G.Adj x (p 0)) {b : ℕ} (pos : 0 < b)
    (free : ∀ i, 1 ≤ i → i ≤ b → ¬near G x (p i)) :
    Path G (front x p) (m+1) ∨
    ∃ i, b < i ∧ i ≤ m ∧ ∃ f : SimpleGraph.cycleGraph (i+2) ↪g G,
        ∀ a, f a = front x p a.val := by
  classical
  by_cases ex : ∃ i, 1 ≤ i ∧ i ≤ m ∧ near G x (p i)
  · let i := Nat.find ex
    obtain ⟨pi,im,hit⟩ : 1 ≤ i ∧ i ≤ m ∧ near G x (p i) := Nat.find_spec ex
    have bi : b < i := lt_of_not_ge fun e => free i pi e hit
    have edge := Or.resolve_left hit (fun eq => h.far 0 i (by omega) im
      (.inr (eq ▸ adj.symm)))
    exact .inr ⟨i,bi,im,h.loop adj (by omega) im edge
      (fun l pl li el => Nat.find_min ex li ⟨pl,by omega,el⟩)⟩
  left
  refine ⟨frontLine adj h.walk,?_,?_⟩
  · rintro (_|i) hi
    · exact adj
    · exact h.edge i (by omega)
  · rintro i (_|l) il lm
    · omega
    cases i with
    | zero => exact fun e => ex ⟨l,by omega,by omega,e⟩
    | succ i => exact h.far i l (by omega) (by omega)

theorem answer (pc : 0 < c) {C B : Fin c → V} {r : V} (l : ¬ CopsCanWinFrom G c C r)
    (mv : ∀ i, near G (C i) (B i)) (danger : G.Adj (B ⟨0,by omega⟩) r) :
    ∃ x, G.Adj x r ∧ (¬CopsCanWinFrom G c B x) ∧ ∀ i, ¬near G x (B i) := by
  obtain ⟨x,hx,lose⟩ : ∃ x, (x=r ∨ G.Adj r x) ∧ ¬CopsCanWinFrom G c B x := by
    by_contra! win
    exact l (.step _ _ B (fun i => (mv i).imp_left Eq.symm) win)
  have safe (i) : ¬near G x (B i) :=
    fun e => lose (Op606Rotation.covered_win ⟨i,flip e⟩)
  exact ⟨x,(hx.resolve_left (fun e => safe ⟨0,by omega⟩ (.inr (e.symm ▸ danger.symm)))).symm,lose,safe⟩

def aim (c j : ℕ) (p : ℕ → V) : Fin c → V := fun i =>
  if i.val+2 ≤ j then p (i.val+1) else p (i.val+2)

def ready (G : SimpleGraph V) (c j : ℕ) (p : ℕ → V) : Prop :=
  ∃ C : Fin c → V, (¬ CopsCanWinFrom G c C (p 0)) ∧ ∀ i, near G (C i) (aim c j p i)

theorem readyA (j : ℕ) (h : line G p)
    (loss : ¬ CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0)) : ready G c j p := by
  refine ⟨_,loss,fun i => ?_⟩
  unfold aim
  split
  · exact flip (h _)
  · exact .inl rfl

theorem openGap (h : Path G p m) (lo : 2 ≤ j) (hi : j ≤ c+1) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hready : ready G c j p)
    (stop : ∀ x, Path G (front x p) (m+1) → (¬CopsCanWinFrom G c (aim c j p) x) → False) :
    ∃ x, G.Adj x (p 0) ∧ G.Adj x (p j) ∧
      (¬CopsCanWinFrom G c (aim c j p) x) ∧
      ∀ l, 1 ≤ l → l ≤ c+1 → l ≠ j → ¬near G x (p l) := by
  obtain ⟨C,l,mv⟩ := hready
  have danger : G.Adj (aim c j p ⟨0,by omega⟩) (p 0) := by
    rw [aim,if_pos (by dsimp; omega)]
    exact (h.edge 0 (by omega)).symm
  obtain ⟨x,e,lose,safe⟩ := answer (by omega) l mv danger
  have free (a : ℕ) (pa : 1 ≤ a) (ha : a ≤ c+1) (ne : a≠j) : ¬near G x (p a) := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · have q := safe ⟨a-1,by omega⟩
      simp only [aim] at q
      rwa [if_pos (by omega),Nat.sub_add_cancel pa] at q
    · have q := safe ⟨a-2,by omega⟩
      simp only [aim] at q
      rwa [if_neg (by omega),Nat.sub_add_cancel (by omega : 2 ≤ a)] at q
  refine ⟨x,e,?_,lose,free⟩
  by_contra no
  have clear (a : ℕ) (pa : 1 ≤ a) (ha : a ≤ c+1) : ¬near G x (p a) := by
    by_cases q : a=j
    · subst a
      exact fun z => no (Or.resolve_left z (fun eq =>
        h.far 0 j lo (by omega) (.inr (eq ▸ e.symm))))
    exact free _ pa ha q
  rcases h.push e (by omega : 0 < c+1) clear with path|⟨i,ii,_,f,_⟩
  · exact stop x path lose
  · exact hh ⟨i+2,by omega,by omega,⟨f⟩⟩

def roster (c j : ℕ) (p u : ℕ → V) (k : ℕ) : Fin c → V := fun i =>
  if i.val+2 ≤ j then
    if i.val+1 < k then u (i.val+2) else p (i.val+1-k)
  else if k = 0 then p (i.val+2) else p (i.val+1)

def other (G : SimpleGraph V) (c j : ℕ) (x a b : V) : Prop :=
  ∃ n, c+4 ≤ n+j ∧ n ≤ c+3 ∧ ∃ g : SimpleGraph.cycleGraph n ↪g G,
    ∃ k : ℕ, ∃ hk : k+2 < n,
      g ⟨k,by omega⟩ = x ∧ g ⟨k+1,by omega⟩ = a ∧ g ⟨k+2,hk⟩ = b

theorem chase (h : Path G p m) (lo : 2 ≤ j) (hi : j ≤ c) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (maximal : ∀ u, Path G u (m+1) → ¬ready G c j u)
    (x : V) (e : G.Adj x (p 0)) :
    ∀ k, k ≤ j → ∀ u : ℕ → V, Path G u (m-j+k+1) → u k=x →
    (∀ i, u (k+1+i)=p (j+i)) →
    (¬CopsCanWinFrom G c (roster c j p u k) (u 0)) → other G c j x (p j) (p (j+1)) := by
  suffices aux : ∀ d k, d+k=j → ∀ u : ℕ → V, Path G u (m-j+k+1) → u k=x →
      (∀ i, u (k+1+i)=p (j+i)) →
      (¬CopsCanWinFrom G c (roster c j p u k) (u 0)) → other G c j x (p j) (p (j+1)) from
    fun k lt => aux (j-k) k (by omega)
  intro d
  induction d with
  | zero =>
    intro k ke u hu ux tail l
    have kj : k=j := by omega
    subst k
    rw [Nat.sub_add_cancel (by omega : j ≤ m)] at hu
    exfalso
    apply maximal u hu
    apply readyA j hu.walk
    have eq : roster c j p u j = fun i => u (i.val+2) := by
      funext i
      simp only [roster]
      split
      · rw [if_pos (by omega)]
      · rw [if_neg (by omega)]
        have he := tail (i.val+1-j)
        rwa [show j+1+(i.val+1-j)=i.val+2 by omega,
          show j+(i.val+1-j)=i.val+1 by omega,eq_comm] at he
    rwa [← eq]
  | succ d ih =>
    intro k ke u hu ux tail l
    let B := roster c j p (front x u) (k+1)
    have showB (i : Fin c) : B i = if i.val+2 ≤ j then
        if i.val < k then u (i.val+1) else p (i.val-k) else p (i.val+1) := by
      simp only [B,roster,Nat.add_lt_add_iff_right,Nat.add_sub_add_right,
        Nat.succ_ne_zero,if_false]
      rfl
    have mv (i : Fin c) : near G (roster c j p u k i) (B i) := by
      rw [showB,roster]
      by_cases ji : i.val+2 ≤ j
      · rw [if_pos ji,if_pos ji]
        rcases lt_trichotomy (i.val+1) k with lt|eq|gt
        · rw [if_pos lt,if_pos (by omega)]
          exact flip (hu.walk _)
        · rw [if_neg (by omega),if_pos (by omega),eq,Nat.sub_self,ux]
          exact .inr e.symm
        · rw [if_neg (by omega),if_neg (by omega),
            show i.val+1-k=i.val-k+1 by omega]
          exact flip (h.walk _)
      · rw [if_neg ji,if_neg ji]
        split
        · exact flip (h.walk _)
        · exact .inl rfl
    have danger : G.Adj (B ⟨0,by omega⟩) (u 0) := by
      rw [showB]
      dsimp only
      rw [if_pos lo]
      by_cases pk : 0 < k
      · rw [if_pos pk]
        exact (hu.edge 0 (by omega)).symm
      · have kz : k=0 := by omega
        subst k
        rw [if_neg pk,Nat.zero_sub,ux]
        exact e.symm
    obtain ⟨y,ey,ly,sy⟩ := answer (by omega) l mv danger
    have clear (a : ℕ) (pa : 1 ≤ a) (ba : a ≤ k+1+(c-j)) : ¬near G y (u a) := by
      by_cases ak : a ≤ k
      · have t := sy ⟨a-1,by omega⟩
        rw [showB] at t
        dsimp only at t
        rwa [if_pos (by omega),if_pos (by omega),Nat.sub_add_cancel pa] at t
      · have t := sy ⟨j-1+(a-(k+1)),by omega⟩
        rw [showB] at t
        dsimp only at t
        rw [if_neg (by omega),show j-1+(a-(k+1))+1=j+(a-(k+1)) by omega,
          ← tail,show k+1+(a-(k+1))=a by omega] at t
        exact t
    rcases hu.push ey (by omega : 0 < k+1+(c-j)) clear with good|⟨i,ii,_,f,hf⟩
    · refine ih (k+1) (by omega) (front y u) good ux ?_ ?_
      · intro a
        rw [show k+1+1+a=(k+1+a)+1 by omega]
        exact tail a
      · have same : roster c j p (front y u) (k+1) = B := by
          funext i
          unfold B roster
          rfl
        rw [same]
        exact ly
    have bound : i+2 ≤ c+3 := le_of_not_gt (fun gt => hh ⟨i+2,by omega,by omega,⟨f⟩⟩)
    refine ⟨i+2,by omega,bound,f,k+1,by omega,?_,?_,?_⟩
    · rw [hf]; exact ux
    · rw [hf]; exact tail 0
    · rw [hf]; exact tail 1

theorem force (h : Path G p m) (lo : 2 ≤ j) (hi : j ≤ c) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hready : ready G c j p)
    (maximal : ∀ u, Path G u (m+1) → ¬ready G c j u) :
    ∃ f : SimpleGraph.cycleGraph (j+2) ↪g G,
      ∃ y, ¬near G (f ⟨j,by omega⟩) y ∧
      other G c j (f ⟨0,by omega⟩) (f ⟨j+1,by omega⟩) y := by
  have stop (x : V) (path : Path G (front x p) (m+1))
      (lose : ¬CopsCanWinFrom G c (aim c j p) x) : False := by
    apply maximal _ path
    refine ⟨aim c j p,lose,fun i => ?_⟩
    unfold aim
    split
    · exact flip (h.walk i.val)
    · exact flip (h.walk (i.val+1))
  obtain ⟨x,e,ej,l,clear⟩ := openGap h lo (by omega) size hh hready stop
  obtain ⟨f,hf⟩ := h.loop e lo (by omega) ej (fun i pi ij => clear i pi (by omega) (by omega))
  refine ⟨f,p (j+1),?_,?_⟩
  · rw [hf]
    change ¬near G (front x p j) _
    rw [show front x p j=p (j-1) by cases j with
        | zero => omega
        | succ j => rfl]
    exact h.far _ _ (by omega) (by omega)
  rw [hf,hf]
  change other G c j x (p j) (p (j+1))
  let v := fun i => p (j+i)
  have e0 : G.Adj x (v 0) := ej
  have safe (i : ℕ) (pi : 1 ≤ i) (bi : i ≤ c+1-j) : ¬near G x (v i) :=
    clear _ (by omega) (by omega) (by omega)
  rcases (h.drop j).push e0 (by omega : 0 < c+1-j) safe with good|⟨i,bi,_,g,hg⟩
  · refine chase h lo hi size hh maximal x e 0 (by omega) (front x v) good rfl
      (fun i => ?_) ?_
    · rw [show 0+1+i=i+1 by omega]
      rfl
    · have eq : roster c j p (front x v) 0 = aim c j p := by
        funext a
        simp [roster,aim]
      rw [eq]
      exact l
  · have bound : i+2 ≤ c+3 := le_of_not_gt (fun gt => hh ⟨i+2,by omega,by omega,⟨g⟩⟩)
    refine ⟨i+2,by omega,bound,g,0,by omega,?_,?_,?_⟩ <;> rw [hg] <;> rfl

theorem seed (hc : G.Connected) (pc : 1 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    [Fintype V] (hl : ¬HasCopWinStrategy G c) (j : ℕ) :
    ∃ p, Path G p (c+1) ∧ ready G c j p := by
  obtain ⟨f,l,_⟩ := long_hole_two_consecutive_losses G hc c pc hh hl
  let p := fun i => f ⟨min i (c+1),by omega⟩
  have atSite (i : ℕ) (b : i ≤ c+1) : p i=f ⟨i,by omega⟩ :=
    congrArg f (Fin.ext (min_eq_left b))
  have edge (i : ℕ) (hi : i < c+1) : G.Adj (p i) (p (i+1)) := by
    rw [atSite i (by omega),atSite (i+1) hi,f.map_rel_iff,Op606Canonical.cycle_nat]
    exact .inl rfl
  have walk : line G p := by
    intro i
    by_cases hi : i < c+1
    · exact .inr (edge i hi)
    · exact .inl (congrArg f (Fin.ext (by dsimp; omega)))
  have far (i a : ℕ) (ia : i+2 ≤ a) (ac : a ≤ c+1) : ¬near G (p i) (p a) := by
    rw [atSite i (by omega),atSite a ac]
    rintro (e|e)
    · have b := congrArg Fin.val (f.injective e)
      dsimp only at b
      omega
    · rw [f.map_rel_iff,Op606Canonical.cycle_nat] at e
      simp only [Ne, Fin.ext_iff] at e
      omega
  refine ⟨p,⟨walk,edge,far⟩,readyA j walk ?_⟩
  have eq : (fun i : Fin c => p (i.val+2)) = (fun i => f ⟨2+i.val,by omega⟩) := by
    funext i
    rw [atSite _ (by omega)]
    exact congrArg f (Fin.ext (by dsimp; omega))
  rwa [eq,atSite 0 (by omega)]

end LongHolePair

theorem long_hole_cop_failure_forces_overlapping_cycles {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (c j : ℕ) (lo : 2 ≤ j) (hi : j ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c) :
    ∃ f : SimpleGraph.cycleGraph (j+2) ↪g G,
      ∃ n : ℕ, c+4 ≤ n+j ∧ n ≤ c+3 ∧ ∃ g : SimpleGraph.cycleGraph n ↪g G,
      ∃ k : ℕ, ∃ hk : k+2 < n,
        g ⟨k,by omega⟩ = f ⟨0,by omega⟩ ∧
        g ⟨k+1,by omega⟩ = f ⟨j+1,by omega⟩ ∧
        f ⟨j,by omega⟩ ≠ g ⟨k+2,hk⟩ ∧
        ¬ G.Adj (f ⟨j,by omega⟩) (g ⟨k+2,hk⟩) := by
  classical
  let S := (Finset.range (Fintype.card V)).filter fun m => c+1 ≤ m ∧
    ∃ p, LongHolePair.Path G p m ∧ LongHolePair.ready G c j p
  obtain ⟨q,hq,rq⟩ := LongHolePair.seed hc (by omega) hh hl j
  have ne : S.Nonempty :=
    ⟨c+1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq.bound,le_rfl,q,hq,rq⟩⟩
  let m := S.max' ne
  obtain ⟨_,size,p,h,r⟩ := Finset.mem_filter.mp (show m ∈ S from S.max'_mem ne)
  have maximal (u) (hu : LongHolePair.Path G u (m+1)) : ¬LongHolePair.ready G c j u := by
    intro ru
    have mem : m+1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.bound,by omega,u,hu,ru⟩
    exact (Nat.not_succ_le_self m) (Finset.le_max' S _ mem)
  obtain ⟨f,y,miss,n,lb,ub,g,k,hk,e₁,e₂,e₃⟩ :=
    LongHolePair.force h lo hi size hh r maximal
  subst y
  exact ⟨f,n,lb,ub,g,k,hk,e₁,e₂,fun e => miss (.inl e),fun e => miss (.inr e)⟩
