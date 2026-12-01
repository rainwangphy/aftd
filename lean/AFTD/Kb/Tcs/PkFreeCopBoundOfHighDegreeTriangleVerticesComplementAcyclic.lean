import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDoublePrivateDegree
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberSeparatedEndpointExits
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeComplementAcyclic
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDegreeBound
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.PkFreeMinimalCopCounterexampleLosingHoleThroughEveryEdge
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G

/-!
# pk_free_cop_bound_of_high_degree_triangle_vertices_complement_acyclic

Topic: graphs   Node: 50035d66d133

Provenance: helper lemma. OP-606, arXiv:2610.36290. The triangle-free special case is already Corollary 1 in arXiv:1908.11478. The published confinement degree bound is Corollary 2.5 in https://cdm.ucalgary.ca/article/download/71282/56712/240640.

For k at least six, k minus three cops win on a finite connected graph without an induced path on k vertices if the complement induced by the vertices both lying on triangles and having degree at least 2k minus 6 is a forest. This permits arbitrarily many triangles and arbitrary maximum degree, and includes maximum degree at most 2k minus 7.
-/

namespace Op606Triangle

def onTriangle {V : Type*} (G : SimpleGraph V) (r : V) := ∃ x y, G.Adj r x ∧ G.Adj r y ∧ G.Adj x y

theorem reindex {V : Type*} {G : SimpleGraph V} {c : ℕ} (e : Fin c ≃ Fin c) {C : Fin c → V} {r : V}
    (w : CopsCanWinFrom G c C r) : CopsCanWinFrom G c (fun i => C (e i)) r := by
  induction w with
  | capture C r h =>
    obtain ⟨j,hj⟩ := h; exact .capture _ _ ⟨e.symm j,by simpa using hj⟩
  | step_capture C r D leg cap =>
    obtain ⟨j,hj⟩ := cap
    exact .step_capture _ _ (fun i => D (e i)) (fun i => leg (e i)) ⟨e.symm j,by simpa using hj⟩
  | step C r D leg _ ih => exact .step _ _ (fun i => D (e i)) (fun i => leg (e i)) ih

theorem required {V : Type*} (G : SimpleGraph V) (hc : G.Connected) {k : ℕ} (hk : 6≤k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k) (hs : s.val=1)
    (C : Fin (k-3) → V) (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom G (k-3) C (f s)) :
    onTriangle G (f s) := by
  classical
  by_contra none
  have indep (x y) (hx : G.Adj (f s) x) (hy : G.Adj (f s) y) : ¬G.Adj x y := fun e => none ⟨x,y,hx,hy,e⟩
  obtain ⟨n,ke⟩ : ∃ n, k=n+5 := ⟨k-5,by omega⟩
  subst k
  let P := Op606Independent.occupiedPath f
  let site (i : Fin (n+2)) : Fin (n+5) := ⟨i.val+3,by have:=i.isLt; omega⟩
  have atSite (i : Fin (n+2)) : P i=f (site i) := rfl
  have far (i : Fin (n+2)) : f s≠P i ∧ ¬G.Adj (f s) (P i) := by
    rw [atSite]
    have hi := i.isLt
    refine ⟨fun h => ?_,fun e => ?_⟩
    · have eq:=congrArg Fin.val (f.injective h); dsimp [site] at eq; omega
    · have rel:=(Op606Canonical.cycle_nat s (site i)).mp (f.map_rel_iff.mp e); dsimp [site] at rel; omega
  have close (z : V) (rz : G.Adj (f s) z) : ∃ i, G.Adj z (P i) := by
    let zero : Fin (n+5) := ⟨0,by omega⟩
    let two : Fin (n+5) := ⟨2,by omega⟩
    have sTwo : G.Adj (f s) (f two) := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat s two).mpr (.inl (by dsimp [two]; omega)))
    by_cases on : ∃ t,z=f t
    · obtain ⟨t,rfl⟩ := on
      have rel := (Op606Canonical.cycle_nat s t).mp (f.map_rel_iff.mp rz)
      rcases (show t.val=0 ∨ t.val=2 by omega) with h|h
      · let i : Fin (n+2) := ⟨n+1,by omega⟩
        refine ⟨i,?_⟩
        rw [atSite,f.map_rel_iff,Op606Canonical.cycle_nat]
        refine .inr (.inr (.inl ⟨h,rfl,?_⟩))
        intro eq; have ne:=congrArg Fin.val eq; dsimp [site,i] at ne; omega
      · refine ⟨0,?_⟩
        rw [atSite,f.map_rel_iff,Op606Canonical.cycle_nat]
        exact .inl (by dsimp [site]; omega)
    have away (i) : z≠f i := fun eq => on ⟨i,eq⟩
    obtain ⟨t,ht,zt⟩ := Op606Private.outside_pair (by omega) hp f z away ⟨s,rz.symm⟩
    have high : 3≤t.val := by
      by_contra! h
      have eq : t=two := Fin.ext (by dsimp [two]; omega)
      exact indep _ _ rz sTwo (eq ▸ zt)
    let i : Fin (n+2) := ⟨t.val-3,by have:=t.isLt; omega⟩
    have eq : site i=t := Fin.ext (by dsimp [site,i]; omega)
    exact ⟨i,by rw [atSite,eq]; exact zt⟩
  have win := Op606Independent.from_path G hc n hp P (f s) far close indep
  choose idx hidx using fun i : Fin (n+2) => al (site i) (by dsimp [site]; omega)
  have inj : Function.Injective idx := by
    intro i j eq; apply P.injective; exact ((hidx i).symm.trans ((congrArg C eq).trans (hidx j)))
  let e := Equiv.ofBijective idx ⟨inj,Finite.surjective_of_injective inj⟩
  apply lose
  have h : (fun i => P (e.symm i))=C := by
    funext i; have hh:=hidx (e.symm i); change C (e (e.symm i))=P (e.symm i) at hh
    simpa using hh.symm
  exact h ▸ reindex e.symm win

theorem hereditary {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (ac : (Gᶜ.induce {v | d≤G.degree v ∧ onTriangle G v}).IsAcyclic) (T : Set V) [Fintype T]
    [DecidableRel (G.induce T).Adj] :
    ((G.induce T)ᶜ.induce {v | d≤(G.induce T).degree v ∧ onTriangle (G.induce T) v}).IsAcyclic := by
  let U := {x : T | d≤(G.induce T).degree x ∧ onTriangle (G.induce T) x}
  let W := {x : V | d≤G.degree x ∧ onTriangle G x}
  have lift (x : U) : x.val.val∈W := by
    obtain ⟨a,b,ra,rb,ab⟩ := x.property.2
    exact ⟨x.property.1.trans (Op606High.degree_sub G T x.val),a.val,b.val,ra,rb,ab⟩
  let h : (G.induce T)ᶜ.induce U →g Gᶜ.induce W := {
    toFun := fun x => ⟨x.val.val,lift x⟩
    map_rel' := by
      intro x y e
      obtain ⟨ne,non⟩ := ((G.induce T).compl_adj _ _).mp e
      exact (G.compl_adj _ _).mpr ⟨fun eq => ne (Subtype.ext eq),non⟩ }
  exact ac.comap h (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun y : W => y.val) eq)))


theorem edge_witness {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {k : ℕ} (hk : 6≤k) (hp : IsPkFree G k) (lose : ¬HasCopWinStrategy G (k-3))
    (minimal : ∀ T : Set V, T≠Set.univ → (G.induce T).Connected → HasCopWinStrategy (G.induce T) (k-3))
    (v b : V) (vb : G.Adj v b) :
    ∃ r u, (2*k-6 ≤ G.degree r ∧ onTriangle G r) ∧ v≠r ∧ ¬G.Adj v r ∧ ¬G.Adj b r ∧ G.Adj v u ∧ G.Adj u r := by
  obtain ⟨f,s,hs,⟨i,hi,ei⟩,⟨j,hj,ej⟩,C,al,lost⟩ :=
    pk_free_minimal_cop_counterexample_losing_hole_through_every_edge G hc (by omega) hp lose minimal v b vb
  let zero : Fin k := ⟨0,by omega⟩
  have dif : i≠s := fun eq => by have t:=congrArg Fin.val eq; omega
  have iz : i≠zero := fun eq => by have t:=congrArg Fin.val eq; change i.val=0 at t; omega
  refine ⟨f s,f zero,⟨pk_free_losing_middle_hole_double_private_degree G hk hp f s hs C al lost,required G hc hk hp f s hs C al lost⟩,?_,?_,?_,?_,?_⟩
  · rw [←ei]; exact fun eq => dif (f.injective eq)
  · rw [←ei]; intro e
    have h := (Op606Canonical.cycle_nat i s).mp (f.map_rel_iff.mp e)
    omega
  · rw [←ej]; intro e
    have h := (Op606Canonical.cycle_nat j s).mp (f.map_rel_iff.mp e)
    omega
  · rw [←ei]
    exact f.map_rel_iff.mpr ((Op606Canonical.cycle_nat i zero).mpr (.inr (.inr (.inr ⟨rfl,hi,iz⟩))))
  · exact f.map_rel_iff.mpr ((Op606Canonical.cycle_nat zero s).mpr (.inl (by simpa [zero] using hs.symm)))

end Op606Triangle

theorem pk_free_cop_bound_of_high_degree_triangle_vertices_complement_acyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) {k : ℕ} (hk : 6≤k) (hp : IsPkFree G k)
    (forest : (Gᶜ.induce {v | 2*k-6 ≤ G.degree v ∧ Op606Triangle.onTriangle G v}).IsAcyclic) : HasCopWinStrategy G (k-3) := by
  classical
  let claim (n : ℕ) := ∀ (W : Type _) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj], Fintype.card W=n →
    H.Connected → IsPkFree H k → (Hᶜ.induce {v | 2*k-6 ≤ H.degree v ∧ Op606Triangle.onTriangle H v}).IsAcyclic → HasCopWinStrategy H (k-3)
  have all (n : ℕ) : claim n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ H _ size conn noPath ac
      by_contra lose
      have min (T : Set W) (proper : T≠Set.univ) (ct : (H.induce T).Connected) :
          HasCopWinStrategy (H.induce T) (k-3) := by
        have ne : ∃ x, x∉T := by by_contra! full; exact proper (Set.eq_univ_of_forall full)
        obtain ⟨x,hx⟩ := ne
        apply ih (Fintype.card T) (size ▸ Fintype.card_subtype_lt hx) T (H.induce T) rfl ct _ (Op606Triangle.hereditary H (2*k-6) ac T)
        rintro ⟨f⟩
        exact noPath ⟨f.trans (SimpleGraph.Embedding.induce T)⟩
      have neighbor (x : W) : ∃ b, H.Adj x b := by
        by_contra! isolated
        apply lose
        refine ⟨fun _ => x,fun r => .capture _ _ ⟨⟨0,by omega⟩,?_⟩⟩
        have back {y z} (p : H.Walk y z) (eq : y=x) : y=z := by
          cases p with
          | nil => rfl
          | cons e _ => exact (isolated _ (eq ▸ e)).elim
        exact back (conn x r).some rfl
      let U := {x : W | 2*k-6 ≤ H.degree x ∧ Op606Triangle.onTriangle H x}
      let F := Hᶜ.induce U
      have witness := Op606Triangle.edge_witness H conn hk noPath lose min
      obtain ⟨b,ab⟩ := neighbor conn.nonempty.some
      obtain ⟨r,_,hr,_,_,_,_,_⟩ := witness _ b ab
      apply Op606High.two_neighbors_force_cycle F ⟨r,hr⟩ _ ac
      intro v
      obtain ⟨b,vb⟩ := neighbor v.val
      obtain ⟨r,u,high,vr,novr,_,vu,ur⟩ := witness _ b vb
      obtain ⟨s,_,large,vs,novs,nous,_,_⟩ := witness _ u vu
      refine ⟨⟨r,high⟩,⟨s,large⟩,?_,(H.compl_adj _ _).mpr ⟨vr,novr⟩,(H.compl_adj _ _).mpr ⟨vs,novs⟩⟩
      intro eq
      have rs : r=s := congrArg Subtype.val eq
      exact nous (rs ▸ ur)
  exact all (Fintype.card V) V G rfl hc hp forest
