import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDoublePrivateDegree
import AFTD.Kb.Tcs.PkFreeCopWinOfAlmostSimplicialVertex
import AFTD.Kb.Tcs.PkFreeMinimalCopCounterexampleLosingHoleThroughEveryEdge
import AFTD.Kb.Tcs.CopWinOfCollapsingDominatedRobberRegion
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeCopWinOfTwoVertexSeparator
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.CopWinOfGuardHandoffToInducedPrefix
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# pk_free_cop_win_of_vertex_without_neighborhood_diamond_core

Topic: graphs   Node: bfb40e6b1800

Provenance: helper lemma. OP-606, arXiv:2610.36290. Compare the global claw-free hypothesis of Theorem 3 in arXiv:1908.11478, and the confinement variant of Proposition 2.6, https://cdm.ucalgary.ca/article/download/71282/56712/240640.

In a finite connected graph with no induced k-vertex path, k at least six, k minus three cops suffice if some vertex has the following property. In the complement on its neighbors, repeatedly delete any vertex that has no incident edge contained in two distinct triangles. The deletions exhaust the neighborhood. This includes a vertex lying at the center of no induced claw, and any vertex of degree at most three.
-/

namespace Op606Local

theorem keep_root {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) {k : ℕ} (hk : 5≤k) (hp : IsPkFree G k) (lose : ¬HasCopWinStrategy G (k-3))
    (b₀ v : V) (vb₀ : G.Adj v b₀)
    (minimal : ∀ T : Set V, T≠Set.univ → b₀∈T → (G.induce T).Connected → HasCopWinStrategy (G.induce T) (k-3)) : (G.induce {z | ¬Op606Region.covers G v z}).Preconnected := by
  classical
  by_contra cut
  apply lose
  let S := {z | ¬Op606Region.covers G v z}
  let C (_ : Fin (k-3)) := v
  let keep : Fin (k-3) := ⟨0,by omega⟩
  let free : Fin (k-3) := ⟨1,by omega⟩
  have diff : free≠keep := fun eq => by have h:=congrArg Fin.val eq; change 1=0 at h; omega
  let M := Finset.univ.erase keep
  have fm : free∈M := Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩
  have nk : keep∉M := Finset.notMem_erase _ _
  refine ⟨C,fun r => ?_⟩
  by_cases sr : r∈S
  swap
  · exact Op606Rotation.covered_win ⟨keep,Classical.not_not.mp sr⟩
  obtain ⟨D,E,rd,ne,subD,subE,connD,connE,bd,be,sep⟩ := Op606Separator.parts G S cut r sr
  have nv : v∉S := fun hn => hn (.inl rfl)
  have border (T : Set V) (st : T⊆S) (bt : Op606Separator.closed G S T) (x) (hx : x∈T) (z)
      (e : G.Adj x z) (nz : z∉T) : G.Adj v z := by
    have cov : Op606Region.covers G v z := Classical.not_not.mp (bt x hx z e nz)
    exact cov.resolve_left (fun eq => st hx (.inr (eq ▸ e.symm)))
  have touch (T : Set V) (st : T⊆S) (bt : Op606Separator.closed G S T) (n : T.Nonempty) :
      ∃ b, G.Adj v b ∧ ∃ x∈T, G.Adj b x := by
    obtain ⟨z,hz⟩ := n
    obtain ⟨b,nb,x,hx,e⟩ := Op606Region.exit_exists hc T hz (fun h => nv (st h))
    exact ⟨b,border T st bt x hx b e nb,x,hx,e.symm⟩
  have mixed (b : V) : ∃ y∈E, ¬G.Adj b y := by
    by_contra! covers
    have red := cop_win_of_collapsing_dominated_robber_region G hc (by omega : 2≤k-3) E v (fun h => nv (subE h))
      (fun x hx z e nz => .inr (border E subE be x hx z e nz)) ⟨b,fun x hx => .inr (covers x hx)⟩
    have proper : Eᶜ≠Set.univ := by
      obtain ⟨x,hx⟩ := ne
      intro eq
      have : x∈Eᶜ := eq ▸ Set.mem_univ x
      exact this hx
    exact lose (red.2 (minimal Eᶜ proper (fun h => subE h (.inr vb₀)) red.1))
  let absent (y : V) := ∀ x∈D, ¬Op606Region.covers G y x
  have antiE (y) (hy : y∈E) : absent y := fun x hx h =>
    h.elim (fun eq => (sep x hx y hy).1 eq.symm) (fun e => (sep x hx y hy).2 e.symm)
  have antiV : absent v := fun _ hx => subD hx
  have prefix_of_both (b) (vb : G.Adj v b) (xb : ∃ x∈E, G.Adj b x) :
      ∃ u t, G.Adj b u ∧ G.Adj u t ∧ b≠t ∧ ¬G.Adj b t ∧ absent u ∧ absent t := by
    obtain ⟨x,xe,bx⟩ := xb
    obtain ⟨y,ye,by'⟩ := mixed b
    rcases Op606Train.scan G E b (connE ⟨x,xe⟩ ⟨y,ye⟩).some by' with ⟨u,t,bu,ut,_⟩|⟨no,_⟩
    · exact ⟨u.val,t.val,bu,ut,fun eq => subE t.property.1 (.inr (eq ▸ vb)),
          t.property.2,antiE u.val u.property,antiE t.val t.property.1⟩
    · exact (no bx).elim
  obtain ⟨b,vb,hitD⟩ := touch D subD bd ⟨r,rd⟩
  obtain ⟨c,vc,hitE⟩ := touch E subE be ne
  have cert : ∃ a u t, G.Adj v a ∧ (∃ x∈D, G.Adj a x) ∧ G.Adj a u ∧ G.Adj u t ∧ a≠t ∧
      ¬G.Adj a t ∧ absent u ∧ absent t := by
    by_cases bE : ∃ y∈E, G.Adj b y
    · obtain ⟨u,t,h⟩ := prefix_of_both b vb bE
      exact ⟨b,u,t,vb,hitD,h⟩
    by_cases cD : ∃ x∈D, G.Adj c x
    · obtain ⟨u,t,h⟩ := prefix_of_both c vc hitE
      exact ⟨c,u,t,vc,cD,h⟩
    have ac : absent c := by
      intro x hx h
      exact h.elim (fun eq => subD hx (.inr (eq ▸ vc))) (fun e => cD ⟨x,hx,e⟩)
    obtain ⟨y,ye,cy⟩ := hitE
    by_cases bc : G.Adj b c
    · exact ⟨b,c,y,vb,hitD,bc,cy,fun eq => subE ye (.inr (eq ▸ vb)),
        fun e => bE ⟨y,ye,e⟩,ac,antiE y ye⟩
    · exact ⟨b,v,c,vb,hitD,vb.symm,vc,fun eq => cD (eq ▸ hitD),bc,antiV,ac⟩
  obtain ⟨a,u,t,va,hit,au,ut,at',non,antiU,antiT⟩ := cert
  let P := Op606Region.triple a u t au ut at' non
  apply cop_win_of_guard_handoff_to_induced_prefix G hc hp P D connD C M ⟨free,fm⟩ _ _ _ _ _ _ r rd
  · have card := Finset.card_erase_of_mem (Finset.mem_univ keep)
    simp only [Finset.card_univ,Fintype.card_fin] at card
    dsimp [M]; omega
  · intro x hx j
    fin_cases j
    · exact fun eq => subD hx (.inr (eq ▸ va))
    · exact fun eq => antiU x hx (.inl eq.symm)
    · exact fun eq => antiT x hx (.inl eq.symm)
  · intro x hx j hn
    fin_cases j
    · exact (hn rfl).elim
    · exact fun e => antiU x hx (.inr e.symm)
    · exact fun e => antiT x hx (.inr e.symm)
  · exact hit
  · exact fun x hx z e nz => .inl ⟨keep,nk,.inr (border D subD bd x hx z e nz)⟩
  · exact .inl (fun x hx z e nz => ⟨keep,nk,.inr (border D subD bd x hx z e nz)⟩)

def prongs {W : Type*} (H : SimpleGraph W) (b v t p q : W) :=
  v≠t ∧ p≠v ∧ p≠t ∧ q≠v ∧ q≠t ∧ p≠q ∧
  H.Adj b v ∧ H.Adj b t ∧ H.Adj b p ∧ H.Adj b q ∧
  ¬H.Adj v t ∧ ¬H.Adj v p ∧ ¬H.Adj v q ∧ ¬H.Adj t p ∧ ¬H.Adj t q

def core {W : Type*} (H : SimpleGraph W) (b : W) :=
  ∃ S : Set W, S.Nonempty ∧ (∀ v∈S, H.Adj b v) ∧
    ∀ v∈S, ∃ t∈S, ∃ p∈S, ∃ q∈S, prongs H b v t p q

theorem lift_prongs {W : Type*} (H : SimpleGraph W) (T : Set W) (b v t p q : T) :
    prongs (H.induce T) b v t p q → prongs H b.val v.val t.val p.val q.val := by
  rintro ⟨vt,pv,pt,qv,qt,pq,rest⟩
  exact ⟨fun eq => vt (Subtype.ext eq),fun eq => pv (Subtype.ext eq),fun eq => pt (Subtype.ext eq),
    fun eq => qv (Subtype.ext eq),fun eq => qt (Subtype.ext eq),fun eq => pq (Subtype.ext eq),rest⟩

theorem lift {W : Type*} (H : SimpleGraph W) (T : Set W) (b : T) : core (H.induce T) b → core H b.val := by
  rintro ⟨S,⟨x,hx⟩,inside,each⟩
  refine ⟨Subtype.val '' S,⟨x.val,x,hx,rfl⟩,?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩; exact inside v hv
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨t,ht,p,hp,q,hq,star⟩ := each v hv
    exact ⟨t.val,⟨t,ht,rfl⟩,p.val,⟨p,hp,rfl⟩,q.val,⟨q,hq,rfl⟩,lift_prongs H T b v t p q star⟩

theorem from_hole {W : Type*} {H : SimpleGraph W} {k c : ℕ} (hk : 6≤k) (np : IsPkFree H k)
    (f : SimpleGraph.cycleGraph k ↪g H) (s : Fin k) (hs : s.val=1) (C : Fin c → W)
    (al : Op606Canonical.aligned f C) (lose : ¬CopsCanWinFrom H c C (f s)) (j : Fin k) (hj : j.val+2=k) (i : Fin k) (hi : i.val+1=k) :
    ∃ t p q, prongs H (f j) (f i) t p q := by
  let a : Fin k := ⟨k-1,by omega⟩
  let d : Fin k := ⟨k-3,by omega⟩
  have ad : a≠d := fun eq => by have h:=congrArg Fin.val eq; dsimp [a,d] at h; omega
  have aj : a≠j := fun eq => by have h:=congrArg Fin.val eq; dsimp [a] at h; omega
  have dj : d≠j := fun eq => by have h:=congrArg Fin.val eq; dsimp [d] at h; omega
  obtain ⟨p,q,ps,qs,pq⟩ := Op606Double.two_singles hk np f s hs C al lose j (by omega) (by omega)
  have miss (w) (hw : Op606Double.single f s j w) (i : Fin k) (hi : 3 ≤ i.val) (ne : i≠j) : ¬H.Adj (f i) w :=
    fun e => ne ((hw.2.2 i hi).mp e.symm)
  have ie : i=a := Fin.ext (by dsimp [a]; omega)
  rw [ie]
  refine ⟨f d,p,q,fun eq => ad (f.injective eq),ps.2.1 _,ps.2.1 _,qs.2.1 _,qs.2.1 _,pq,
    f.map_rel_iff.mpr ((Op606Canonical.cycle_nat j a).mpr (.inl (by dsimp [a]; omega))),
    f.map_rel_iff.mpr ((Op606Canonical.cycle_nat j d).mpr (.inr (.inl (by dsimp [d]; omega)))),
    ((ps.2.2 j (by omega)).mpr rfl).symm,((qs.2.2 j (by omega)).mpr rfl).symm,?_,
    miss p ps a (by dsimp [a]; omega) aj,miss q qs a (by dsimp [a]; omega) aj,
    miss p ps d (by dsimp [d]; omega) dj,miss q qs d (by dsimp [d]; omega) dj⟩
  intro e
  have rel := (Op606Canonical.cycle_nat a d).mp (f.map_rel_iff.mp e)
  dsimp [a,d] at rel; omega

end Op606Local

theorem pk_free_cop_win_of_vertex_without_neighborhood_diamond_core {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) {k : ℕ} (hk : 6≤k) (hp : IsPkFree G k) (b : V) (localBound : ¬Op606Local.core G b) :
    HasCopWinStrategy G (k-3) := by
  classical
  let claim (n : ℕ) := ∀ (W : Type _) [Fintype W] (H : SimpleGraph W), Fintype.card W=n →
    H.Connected → IsPkFree H k → ∀ b : W, ¬Op606Local.core H b → HasCopWinStrategy H (k-3)
  have all (n : ℕ) : claim n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ H size conn np b no
      by_contra lose
      have min (T : Set W) (proper : T≠Set.univ) (inside : b∈T) (ct : (H.induce T).Connected) :
          HasCopWinStrategy (H.induce T) (k-3) := by
        have ne : ∃ x, x∉T := by by_contra! full; exact proper (Set.eq_univ_of_forall full)
        obtain ⟨x,hx⟩ := ne
        apply ih (Fintype.card T) (size ▸ Fintype.card_subtype_lt hx) T (H.induce T) rfl ct _ ⟨b,inside⟩
          (fun h => no (Op606Local.lift H T ⟨b,inside⟩ h))
        rintro ⟨f⟩
        exact np ⟨f.trans (SimpleGraph.Embedding.induce T)⟩
      by_cases nb : ∃ v, H.Adj b v
      swap
      · apply lose
        refine ⟨fun _ => b,fun r => .capture _ _ ⟨⟨0,by omega⟩,?_⟩⟩
        have back {y z} (p : H.Walk y z) (eq : y=b) : y=z := by
          cases p with
          | nil => rfl
          | cons e _ => exact (nb ⟨_,eq ▸ e⟩).elim
        exact back (conn b r).some rfl
      obtain ⟨c,bc⟩ := nb
      have pair : ∃ v y, H.Adj b v ∧ H.Adj b y ∧ v≠y ∧ ¬H.Adj v y := by
        by_contra! clique
        apply lose
        apply pk_free_cop_win_of_almost_simplicial_vertex H conn (by omega) np b c bc
        intro x y bx by' _ _
        by_cases he : x=y
        · exact .inl he
        · exact .inr (clique x y bx by' he)
      let S : Set W := {v | H.Adj b v ∧ ∃ y, H.Adj b y ∧ v≠y ∧ ¬H.Adj v y}
      apply no
      refine ⟨S,?_,fun _ h => h.1,?_⟩
      · obtain ⟨v,y,bv,by',vy,non⟩ := pair
        exact ⟨v,bv,y,by',vy,non⟩
      intro v hv
      obtain ⟨bv,y,by',vy,non⟩ := hv
      have anti := Op606Local.keep_root H conn (by omega) np lose b v bv.symm min
      have hn : ¬Op606Canonical.center (G:=H) (k:=k) (c:=k-3) v b := fun endgame =>
        lose (pk_free_cop_win_of_middle_hole_states_through_edge H (by omega) np v b bv.symm anti
          ⟨y,fun h => h.elim vy non,by'⟩ endgame)
      unfold Op606Canonical.center at hn
      push_neg at hn
      obtain ⟨f,s,hs,⟨i,hi,ei⟩,⟨j,hj,ej⟩,C,al,lost⟩ := hn
      obtain ⟨t,p,q,star⟩ := Op606Local.from_hole hk np f s hs C al lost j hj i hi
      rw [ei,ej] at star
      obtain ⟨vt,pv,pt,qv,qt,pq,bv',bt,bp,bq,nt,avp,avq,tp,tq⟩ := star
      exact ⟨t,⟨bt,v,bv,Ne.symm vt,fun e => nt e.symm⟩,p,⟨bp,v,bv,pv,fun e => avp e.symm⟩,
        q,⟨bq,v,bv,qv,fun e => avq e.symm⟩,vt,pv,pt,qv,qt,pq,bv',bt,bp,bq,nt,avp,avq,tp,tq⟩
  exact all (Fintype.card V) V G rfl hc hp b localBound
