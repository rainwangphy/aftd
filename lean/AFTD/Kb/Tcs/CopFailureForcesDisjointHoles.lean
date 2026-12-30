import AFTD.Prelude
import AFTD.Kb.Tcs.CopFailureOffShortestPath
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cop_failure_forces_disjoint_holes

Topic: graphs   Node: a12feec5dd21

Provenance: original. Related work: Partial result for OP-4150, arXiv:2001.00477 Conjecture 0.1. Uses the shortest path guard and the pursuit lemma long_hole_two_consecutive_losses.

For a finite vertex type V, a connected simple graph G on V and natural numbers c and r with 2*r+1 ≤ c, suppose c cops have no winning strategy on G. There exists a family s of vertex sets indexed by Fin (r+1). Each s(i) is the range of an induced embedding into G of the cycle graph on some n ≥ 4 vertices. For every index i there exists a vertex v of s(i) such that for every later index j, the sets s(i) and s(j) are disjoint and v is nonadjacent to every vertex in s(j).
-/

namespace HolePacking
open LongHoleTrace
variable {V : Type*} {G : SimpleGraph V} {S : Set V} {v a b : V} {k : ℕ}
set_option maxHeartbeats 2000000

theorem bridge (hc : (G.induce S).Connected) (outside : ∀ z ∈ S, ¬ near G v z)
    (va : G.Adj v a) (vb : G.Adj v b) (ab : ¬ near G a b)
    (left : ∃ x : S, G.Adj a x.val) (right : ∃ y : S, G.Adj b y.val) :
    ∃ x y : S, ∃ p : (G.induce S).Walk x y, p.length = (G.induce S).dist x y ∧
      ∃ n, 4 ≤ n ∧ ∃ f : SimpleGraph.cycleGraph n ↪g G,
      v ∈ Set.range f ∧ ∀ i, f i = v ∨ f i = a ∨ f i = b ∨ ∃ j ≤ p.length, f i = (p.getVert j).val := by
  classical
  let H := G.induce S
  let P (d : ℕ) := ∃ x y : S, G.Adj a x.val ∧ G.Adj b y.val ∧ H.dist x y=d
  obtain ⟨u,hu⟩ := left
  obtain ⟨t,ht⟩ := right
  have ex : ∃ d, P d := ⟨_,u,t,hu,ht,rfl⟩
  obtain ⟨x,y,ax,by',hd⟩ := Nat.find_spec ex
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x y
  have dd : p.length=Nat.find ex := hp.trans hd
  have an (z : S) : a ≠ z.val :=
    fun eq => outside _ z.property (.inr (eq ▸ va))
  have bn (z : S) : b ≠ z.val :=
    fun eq => outside _ z.property (.inr (eq ▸ vb))
  have leftClean (j : ℕ) (pj : 0 < j) (bj : j ≤ p.length) :
      ¬ near G a (p.getVert j).val := by
    intro e
    have h : Nat.find ex ≤ H.dist (p.getVert j) y := Nat.find_min' ex
      ⟨_,y,e.resolve_left (an _),by',rfl⟩
    have he : H.dist (p.getVert j) y = p.length-j := (geo hc p hp j bj).2
    omega
  have rightClean (j : ℕ) (bj : j < p.length) : ¬ near G (p.getVert j).val b := by
    intro e
    have h : Nat.find ex ≤ H.dist x (p.getVert j) := Nat.find_min' ex
      ⟨x,_,ax,(flip e).resolve_left (bn _),rfl⟩
    have he : H.dist x (p.getVert j) = j := (geo hc p hp j bj.le).1
    omega
  have pathClean (i j : ℕ) (ij : i+2 ≤ j) (bj : j ≤ p.length) :
      ¬ near G (p.getVert i).val (p.getVert j).val := by
    intro e
    have adj : near H (p.getVert i) (p.getVert j) :=
      e.elim (fun eq => .inl (Subtype.ext eq)) (fun h => .inr h)
    have d := mild adj x
    have di : H.dist x (p.getVert i) = i := (geo hc p hp i (by omega)).1
    have dj : H.dist x (p.getVert j) = j := (geo hc p hp j bj).1
    omega
  let w (i : ℕ) : V :=
    if i=0 then v else if i=1 then a else if i ≤ p.length+2 then (p.getVert (i-2)).val else b
  have wv : w 0=v := rfl
  have wa : w 1=a := rfl
  have wp (i : ℕ) (bi : 2 ≤ i) (hi : i ≤ p.length+2) : w i=(p.getVert (i-2)).val := by
    unfold w
    rw [if_neg (by omega),if_neg (by omega),if_pos hi]
  have wb (i : ℕ) (hi : p.length+3 ≤ i) : w i=b := by
    unfold w
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have lineW : line G w := by
    intro i
    rcases (by omega : i=0 ∨ i=1 ∨ 2 ≤ i) with h|h|h
    · subst i
      exact .inr va
    · subst i
      rw [wa,wp _ (by omega) (by omega),show 1+1-2=0 by omega,p.getVert_zero]
      exact .inr ax
    rcases lt_trichotomy i (p.length+2) with lt|eq|gt
    · rw [wp _ h (by omega),wp _ (by omega) (by omega),show i+1-2=i-2+1 by omega]
      exact .inr (p.adj_getVert_succ (show i-2 < p.length by omega))
    · rw [wp _ h eq.le,wb _ (by omega),eq,Nat.add_sub_cancel,
        p.getVert_of_length_le le_rfl]
      exact .inr by'.symm
    · rw [wb _ (by omega),wb _ (by omega)]
      exact .inl rfl
  have clean (i j : ℕ) (ij : i+2 ≤ j) (bj : j ≤ p.length+3) (gap : j < i+(p.length+3)) :
      ¬near G (w (0+i)) (w (0+j)) := by
    rw [Nat.zero_add,Nat.zero_add]
    rcases (by omega : i=0 ∨ i=1 ∨ 2 ≤ i) with h|h|h
    · subst i
      rw [wv,wp _ (by omega) (by omega)]
      exact outside _ (p.getVert _).property
    · subst i
      rw [wa]
      by_cases b : j ≤ p.length+2
      · rw [wp _ (by omega) b]
        exact leftClean _ (by omega) (by omega)
      rw [wb _ (by omega)]
      exact ab
    rw [wp _ h (by omega)]
    by_cases b : j ≤ p.length+2
    · rw [wp _ (by omega) b]
      exact pathClean _ _ (by omega) (by omega)
    rw [wb _ (by omega)]
    exact rightClean _ (by omega)
  obtain ⟨f,hf⟩ := LongHoleTrace.close (a:=0) (g:=p.length+3) lineW (by omega)
    (by rw [Nat.zero_add,wv,wb _ le_rfl]; exact .inr vb) clean
  refine ⟨x,y,p,hp,p.length+4,by omega,f,⟨⟨0,by omega⟩,?_⟩,fun i => ?_⟩
  · rw [hf]; exact wv
  rw [hf,Nat.zero_add]
  rcases (by omega : i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val) with e|e|e
  · exact .inl (by rw [e,wv])
  · exact .inr (.inl (by rw [e,wa]))
  by_cases b : i.val ≤ p.length+2
  · exact .inr (.inr (.inr ⟨i.val-2,by omega,wp _ e b⟩))
  · exact .inr (.inr (.inl (wb _ (by omega))))

theorem first [Fintype V] (hc : G.Connected) (pk : 1 ≤ k)
    (hl : ¬HasCopWinStrategy G k) :
    ∃ n, 4 ≤ n ∧ Nonempty (SimpleGraph.cycleGraph n ↪g G) := by
  by_cases h : HasHoleOfLengthAtLeast G (k+4)
  · obtain ⟨n,lo,hi,f⟩ := h
    exact ⟨n,by omega,f⟩
  obtain ⟨f,_⟩ := long_hole_two_consecutive_losses G hc k pk h hl
  exact ⟨k+3,by omega,⟨f⟩⟩

theorem split [Fintype V] (hc : G.Connected) (hl : ¬HasCopWinStrategy G (k+2))
    {n : ℕ} (hn : 4 ≤ n) (f : SimpleGraph.cycleGraph n ↪g G) :
    ∃ S : Set V, ∃ T : Set S,
      ((G.induce S).induce T).Connected ∧ ¬HasCopWinStrategy ((G.induce S).induce T) k ∧
      ∃ m, 4 ≤ m ∧ ∃ g : SimpleGraph.cycleGraph m ↪g G,
        f ⟨0,by omega⟩ ∈ Set.range g ∧
        ∀ z : T, z.val.val ∉ Set.range g ∧ ¬G.Adj (f ⟨0,by omega⟩) z.val.val := by
  classical
  let v := f ⟨0,by omega⟩
  let a := f ⟨1,by omega⟩
  let b := f ⟨n-1,by omega⟩
  have va : G.Adj v a := by
    unfold v a
    rw [f.map_rel_iff,Op606Canonical.cycle_nat]
    exact .inl rfl
  have vb : G.Adj v b := by
    unfold v b
    rw [f.map_rel_iff,Op606Canonical.cycle_nat]
    right; right; left
    refine ⟨rfl, Nat.sub_add_cancel (by omega), ?_⟩
    intro e
    have ne : 0 = n-1 := congrArg Fin.val e
    omega
  have ab : ¬near G a b := by
    unfold a b near
    rw [f.map_rel_iff,Op606Canonical.cycle_nat,f.injective.eq_iff]
    simp only [Ne, Fin.ext_iff]; omega
  let D := {z | ¬near G v z}
  have inside (r : V) (i : ℕ) (_ : near G ((SimpleGraph.Walk.nil : G.Walk v v).getVert i)
      (post (.nil : G.Walk v v) r)) (no : ¬near G ((SimpleGraph.Walk.nil : G.Walk v v).getVert i) r) :
      r ∈ D := by
    simpa [D] using no
  obtain ⟨S,sub,cl,conn,l⟩ := takeGuard (k:=k+1) hc (.nil : G.Walk v v) D inside hl
  have out : ∀ z ∈ S, ¬near G v z := fun _ e => sub e
  by_cases hit : ∃ i, f i ∈ S
  · obtain ⟨i,hi⟩ := hit
    have clean (j : Fin n) (lj : 2 ≤ j.val) (uj : j.val ≤ n-2) : f j ∈ D := by
      change ¬near G (f ⟨0,by omega⟩) (f j)
      rw [near,f.map_rel_iff,Op606Canonical.cycle_nat,f.injective.eq_iff]
      simp only [Ne, Fin.ext_iff]; omega
    have gap : 2 ≤ i.val ∧ i.val ≤ n-2 := by
      have e := out _ hi
      unfold v near at e
      rw [f.map_rel_iff,Op606Canonical.cycle_nat,f.injective.eq_iff] at e
      constructor
      · by_contra r
        apply e
        rcases (show i.val=0 ∨ i.val=1 by omega) with h|h
        · exact .inl (Fin.ext h.symm)
        · exact .inr (.inl h.symm)
      · by_contra r
        refine e (.inr (.inr (.inr (.inl ⟨rfl, by omega, ?_⟩))))
        intro eq
        have hi : 0=i.val := congrArg Fin.val eq
        omega
    have all (j : Fin n) (lj : 2 ≤ j.val) (uj : j.val ≤ n-2) : f j ∈ S := by
      suffices ∀ d : ℕ, ∀ t : Fin n, 2 ≤ t.val → t.val ≤ n-2 →
          t.val ≤ i.val+d → i.val ≤ t.val+d → f t ∈ S from
        this n j lj uj (by omega) (by omega)
      intro d
      induction d with
      | zero =>
        intro t _ _ u v
        rwa [show t=i by exact Fin.ext (by omega)]
      | succ d ih =>
        intro t lt ut u v
        rcases lt_trichotomy t.val i.val with e|e|e
        · apply cl _ (ih ⟨t.val+1,by omega⟩ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega)) _ (clean t lt ut)
          rw [f.map_rel_iff,Op606Canonical.cycle_nat]
          exact .inr (.inl rfl)
        · rwa [Fin.ext e]
        · apply cl _ (ih ⟨t.val-1,by omega⟩ (by dsimp; omega) (by dsimp; omega)
            (by dsimp; omega) (by dsimp; omega)) _ (clean t lt ut)
          rw [f.map_rel_iff,Op606Canonical.cycle_nat]
          exact .inl (by dsimp; omega)
    have left : ∃ x : S, G.Adj a x.val := by
      refine ⟨⟨_,all ⟨2,by omega⟩ le_rfl (by dsimp; omega)⟩,?_⟩
      change G.Adj (f ⟨1,by omega⟩) (f ⟨2,by omega⟩)
      rw [f.map_rel_iff,Op606Canonical.cycle_nat]
      exact .inl rfl
    have right : ∃ x : S, G.Adj b x.val := by
      refine ⟨⟨_,all ⟨n-2,by omega⟩ (by dsimp; omega) le_rfl⟩,?_⟩
      change G.Adj (f ⟨n-1,by omega⟩) (f ⟨n-2,by omega⟩)
      rw [f.map_rel_iff,Op606Canonical.cycle_nat]
      exact .inr (.inl (by dsimp; omega))
    obtain ⟨x,y,p,hp,m,hm,g,mem,support⟩ := bridge conn out va vb ab left right
    obtain ⟨T,free,co,loss⟩ := cop_failure_off_shortest_path _ conn k l p hp
    refine ⟨S,T,co,loss,m,hm,g,mem,fun z => ⟨?_,fun e => out _ z.val.property (.inr e)⟩⟩
    rintro ⟨w,ew⟩
    have no := out _ z.val.property
    rw [← ew] at no
    rcases support w with e|e|e|⟨j,hj,e⟩
    · exact no (.inl e.symm)
    · exact no (.inr (e.symm ▸ va))
    · exact no (.inr (e.symm ▸ vb))
    · exact free _ hj ((show p.getVert j=z.val from Subtype.ext (e.symm.trans ew)).symm ▸ z.property)
  · obtain ⟨z⟩ := conn.nonempty
    obtain ⟨T,_,co,loss⟩ := cop_failure_off_shortest_path _ conn k l
      (.nil : (G.induce S).Walk z z) (by simp)
    refine ⟨S,T,co,loss,n,hn,f,⟨_,rfl⟩,fun t => ⟨?_,fun e => out _ t.val.property (.inr e)⟩⟩
    rintro ⟨i,e⟩
    exact hit ⟨i,e.symm ▸ t.val.property⟩

theorem insert {W : Type*} {H : SimpleGraph W} (e : H ↪g G)
    {n : ℕ} (hn : 4 ≤ n) (f : SimpleGraph.cycleGraph n ↪g G)
    (v : V) (hv : v ∈ Set.range f)
    (out : ∀ z, e z ∉ Set.range f ∧ ¬G.Adj v (e z))
    (p : ∃ s : Fin (k+1) → Set W,
      (∀ i, ∃ n, 4 ≤ n ∧ ∃ f : SimpleGraph.cycleGraph n ↪g H, Set.range f = s i) ∧
      ∀ i, ∃ v ∈ s i, ∀ j, i < j → Disjoint (s i) (s j) ∧ ∀ z ∈ s j, ¬H.Adj v z) : ∃ s : Fin (k+1+1) → Set V,
      (∀ i, ∃ n, 4 ≤ n ∧ ∃ f : SimpleGraph.cycleGraph n ↪g G, Set.range f = s i) ∧
      ∀ i, ∃ v ∈ s i, ∀ j, i < j → Disjoint (s i) (s j) ∧ ∀ z ∈ s j, ¬G.Adj v z := by
  obtain ⟨s,holes,ord⟩ := p
  let q : Fin (k+1+1) → Set V := Fin.cons (Set.range f) (fun i => e '' s i)
  refine ⟨q,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨n,hn,f,rfl⟩
    | succ i =>
      obtain ⟨m,hm,g,hg⟩ := holes i
      let F : SimpleGraph.cycleGraph m ↪g G :=
        { toFun := fun j => e (g j)
          inj' := e.injective.comp g.injective
          map_rel_iff' := by intro u w; exact e.map_rel_iff.trans g.map_rel_iff }
      refine ⟨m,hm,F,?_⟩
      change Set.range (fun j => e (g j)) = e '' s i
      rw [← hg]
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨g i,⟨i,rfl⟩,rfl⟩
      · rintro ⟨_,⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
  · intro i
    cases i using Fin.cases with
    | zero =>
      refine ⟨v,hv,?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hj).elim
      | succ j =>
        change Disjoint (Set.range f) (e '' s j) ∧ ∀ z ∈ e '' s j, ¬G.Adj v z
        constructor
        · rw [Set.disjoint_left]
          rintro _ h ⟨y,_,rfl⟩
          exact (out y).1 h
        · rintro _ ⟨y,_,rfl⟩
          exact (out y).2
    | succ i =>
      obtain ⟨x,hx,ox⟩ := ord i
      refine ⟨e x,Set.mem_image_of_mem _ hx,?_⟩
      intro j hj
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hj).elim
      | succ j =>
        obtain ⟨dj,sep⟩ := ox j (by simpa only [Fin.succ_lt_succ_iff] using hj)
        change Disjoint (e '' s i) (e '' s j) ∧ ∀ z ∈ e '' s j, ¬G.Adj (e x) z
        constructor
        · rw [Set.disjoint_left]
          rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,eq⟩
          exact Set.disjoint_left.mp dj hy (e.injective eq ▸ hz)
        · rintro _ ⟨y,hy,rfl⟩ a
          exact sep y hy (e.map_rel_iff.mp a)

end HolePacking

theorem cop_failure_forces_disjoint_holes {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (c r : ℕ) (lo : 2*r+1 ≤ c) (hl : ¬HasCopWinStrategy G c) :
    ∃ s : Fin (r+1) → Set V,
      (∀ i, ∃ n, 4 ≤ n ∧ ∃ f : SimpleGraph.cycleGraph n ↪g G, Set.range f = s i) ∧
      ∀ i, ∃ v ∈ s i, ∀ j, i < j → Disjoint (s i) (s j) ∧ ∀ z ∈ s j, ¬G.Adj v z := by
  classical
  induction r generalizing V c with
  | zero =>
    obtain ⟨n,hn,⟨f⟩⟩ := HolePacking.first hc (by omega) hl
    refine ⟨fun _ => Set.range f,fun _ => ⟨n,hn,f,rfl⟩,?_⟩
    intro i
    exact ⟨_,⟨⟨0,by omega⟩,rfl⟩,fun j h => False.elim (by omega)⟩
  | succ r ih =>
    obtain ⟨n,hn,⟨f⟩⟩ := HolePacking.first hc (by omega) hl
    obtain ⟨k,hk⟩ : ∃ k, c=k+2 := ⟨c-2,by omega⟩
    subst c
    obtain ⟨S,T,conn,loss,m,hm,g,mem,away⟩ := HolePacking.split hc hl hn f
    let H := (G.induce S).induce T
    let e : H ↪g G :=
      { toFun := fun z => z.val.val
        inj' := fun _ _ h => Subtype.ext (Subtype.ext h)
        map_rel_iff' := by intros; rfl }
    exact HolePacking.insert e hm g _ mem away (ih H conn k (by omega) loss)
