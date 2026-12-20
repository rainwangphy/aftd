import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedFarRegionOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleFourSiteGateComplete
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeMiddleHoleNearLossShiftsToPrecedingSite
import AFTD.Kb.Tcs.PkFreeMiddleHoleLossRequiresBothAlternatingTriples
import AFTD.Kb.Tcs.PkFreeMiddleHoleLossRequiresNearTriple
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDoublePrivateDegree
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeComplementAcyclic
import AFTD.Kb.Tcs.PkFreeMinimalCopCounterexampleLosingHoleThroughEveryEdge
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberOfLengthAtLeastEight
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDegreeBound
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C

/-!
# pk_free_cop_bound_of_no_high_degree_k_hole_with_triangles_on_all_edges

Topic: graphs   Node: 188c065a8e1f

Provenance: original. Related work: OP-606, Conjecture 1.1 of arXiv:2610.36290. Compare the hole exclusion in arXiv:2001.00477 and the earlier AFTD degree and triangle obstruction (2026-12-01, OP-606). The argument combines site replacement and the pursuit on a guarded subdivision with an augmentation of the private-neighbor count.

Let k be at least eight and let G be a finite connected graph with no induced path on k vertices. If G contains no induced cycle on k vertices whose vertices all have degree at least 2k minus 5 in G and whose edges each belong to a triangle in G, then k minus three cops have a winning strategy on G.
-/

namespace Op606Circuit
open Op606Rotation
set_option maxHeartbeats 4000000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : Nat}

theorem aligned (f : SimpleGraph.cycleGraph k ↪g G) : Op606Canonical.aligned f (block f) := by
  intro j hj
  exact ⟨⟨j.val-3,by have:=j.isLt;omega⟩,by unfold block;apply congrArg f;apply Fin.ext;dsimp;omega⟩

theorem normalized (f : SimpleGraph.cycleGraph k ↪g G) (s : Fin k)
    (C : Fin (k-3) → V) (al : Op606Canonical.aligned f C)
    (lose : ¬CopsCanWinFrom G (k-3) C (f s)) :
    ¬CopsCanWinFrom G (k-3) (block f) (f s) := by
  intro win
  apply lose
  refine Op606Guard.rearrange ?_ ?_ win
  · intro i j e
    unfold block at e
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val (f.injective e)))
  · exact fun i => al ⟨i.val+3,by have:=i.isLt;omega⟩ (by dsimp;omega)

theorem large (G : SimpleGraph V) [DecidableRel G.Adj] (hk : 8≤k) (hc : G.Connected)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (s : Fin k) (hs : s.val=1) (lose : ¬CopsCanWinFrom G (k-3) (block f) (f s)) :
    2*k-5 ≤ G.degree (f s) := by
  classical
  have al:=aligned f
  let C:=block f
  have L:=lose
  rw [show s=⟨1,by omega⟩ from Fin.ext hs] at L
  obtain ⟨y,Y,ly⟩:=pk_free_middle_hole_loss_requires_near_triple G (by omega) hp f L
  obtain ⟨z,_,Z,_⟩:=(pk_free_middle_hole_loss_requires_both_alternating_triples G hc hk hp f y Y ly).1
  have nz : z∈G.neighborFinset (f s) :=
    by rw [SimpleGraph.mem_neighborFinset];exact ((Z s).mpr (.inl hs)).symm
  have extra (w : V) (j : Fin k)
      (p : ∀ t : Fin k, 3 ≤ t.val → (G.Adj w (f t) ↔ t=j)) : w≠z := by
    intro eq
    subst w
    have a:= (p ⟨3,by omega⟩ (by dsimp;omega)).mp ((Z _).mpr (.inr (.inl rfl)))
    have b:= (p ⟨k-1,by omega⟩ (by dsimp;omega)).mp ((Z _).mpr (.inr (.inr (by dsimp;omega))))
    have:=congrArg Fin.val (a.trans b.symm)
    dsimp at this;omega
  let site (i : Fin (k-3)) : Fin k := ⟨i.val+3,by have := i.isLt; omega⟩
  let mid (i : Fin (k-5)) : Fin k := ⟨i.val+4,by have := i.isLt; omega⟩
  have high (i) : 3 ≤ (site i).val := by dsimp [site]; omega
  have mh (i) : 3 < (mid i).val := by dsimp [mid]; omega
  have mtop (i) : (mid i).val+1<k := by dsimp [mid]; have := i.isLt; omega
  choose pp qq hp' hq' different using fun i => Op606Double.two_singles (by omega) hp f s hs C al lose (mid i) (mh i) (mtop i)
  choose u nu ou su using fun i => Op606Private.private_neighbor (by omega) hp f s hs C al lose (site i) (high i)
  let v (i : Fin (k-5)) := if pp i=u ⟨i.val+1,by have := i.isLt; omega⟩ then qq i else pp i
  have vs (i) : Op606Double.single f s (mid i) (v i) := by dsimp [v]; split_ifs <;> first | exact hp' _ | exact hq' _
  have apart (i) : v i≠u ⟨i.val+1,by have := i.isLt; omega⟩ := by
    dsimp [v]; split_ifs with he
    · exact fun eq => different i (he.trans eq.symm)
    · exact he
  have un : Function.Injective u := by
    intro i j eq
    have e := (su i (site j) (high j)).mp (eq ▸ (su j (site j) (high j)).mpr rfl)
    have val := congrArg Fin.val e
    exact Fin.ext (by dsimp [site] at val; omega)
  have vn : Function.Injective v := by
    intro i j eq
    have e := ((vs i).2.2 (mid j) (by have := mh j; omega)).mp
      (eq ▸ ((vs j).2.2 (mid j) (by have := mh j; omega)).mpr rfl)
    have val := congrArg Fin.val e
    exact Fin.ext (by dsimp [mid] at val; omega)
  let A := Finset.univ.image u
  let B := Finset.univ.image v
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z inA inB
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp inA
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp inB
    have same := hi.trans hj.symm
    have e := (su i (mid j) (by have := mh j; omega)).mp
      (same ▸ ((vs j).2.2 (mid j) (by have := mh j; omega)).mpr rfl)
    have val := congrArg Fin.val e
    have ii : i=⟨j.val+1,by have := j.isLt; omega⟩ := Fin.ext (by dsimp [mid,site] at val; dsimp; omega)
    exact apart j (same.symm.trans (congrArg u ii))
  have ext (t : Fin k) : f t∉A∪B := by
    intro h
    rcases Finset.mem_union.mp h with ha|hb
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp ha; exact ou i t eq
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hb; exact (vs i).2.1 t eq
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨2,by omega⟩
  have neq : f a≠f b := fun eq => by have h:=congrArg Fin.val (f.injective eq); change 0=2 at h; omega
  have ea : G.Adj (f s) (f a) := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat s a).mpr (.inr (.inl (by simpa [a] using hs.symm))))
  have eb : G.Adj (f s) (f b) := f.map_rel_iff.mpr ((Op606Canonical.cycle_nat s b).mpr (.inl (by change s.val+1=2; omega)))
  have sub : insert (f a) (insert (f b) (A∪B))⊆G.neighborFinset (f s) := by
    intro z hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hz with rfl|hh
    · exact ea
    rcases Finset.mem_insert.mp hh with rfl|hh
    · exact eb
    rcases Finset.mem_union.mp hh with ha|hb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha; exact nu i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb; exact (vs i).1
  have off : z∉insert (f a) (insert (f b) (A∪B)) := by
    have out : ∀ i, z≠f i := by
      intro i eq
      have x:=(Z ⟨3,by omega⟩).mpr (.inr (.inl rfl))
      have y':=(Z ⟨k-1,by omega⟩).mpr (.inr (.inr (by dsimp;omega)))
      rw [eq,f.map_rel_iff,Op606Long.cycle_adjacency (by omega)] at x y'
      dsimp [Op606Long.cyclic] at x y';omega
    simp only [Finset.mem_insert,Finset.mem_union]
    rintro (r|r|r|r)
    · exact out _ r
    · exact out _ r
    · obtain ⟨i,_,ei⟩:=Finset.mem_image.mp r
      exact extra _ _ (su i) ei
    · obtain ⟨i,_,ei⟩:=Finset.mem_image.mp r
      exact extra _ _ (vs i).2.2 ei
  have le := Finset.card_lt_card (Finset.ssubset_iff_of_subset sub |>.mpr ⟨z,nz,off⟩)
  simp [neq,ext,Finset.card_union_of_disjoint dis,A,B,Finset.card_image_of_injective _ un,Finset.card_image_of_injective _ vn] at le
  omega
end Op606Circuit

namespace Op606Circuit
open Op606Rotation
set_option maxHeartbeats 3400000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : Nat} [NeZero k]

def strong (f : SimpleGraph.cycleGraph k ↪g G) (i : Fin k) :=
  2*k-5 ≤ G.degree (f i) ∧ ∃ z, G.Adj z (f i) ∧ G.Adj z (f (i+1))

theorem start (hk : 8≤k) (hc : G.Connected) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G)
    (lose : ¬CopsCanWinFrom G (k-3) (block f) (f ⟨1,by omega⟩)) :
    strong f ⟨1,by omega⟩ := by
  let s : Fin k:=⟨1,by omega⟩
  have hk':6≤k:=by omega
  let F:=Op606Double.reverseHole hk' f
  have self : F s=f s := congrArg f (show Op606Double.mirror hk' s=s from
    Fin.ext (by simp [Op606Double.mirror,s]))
  have al : Op606Canonical.aligned F (block f) := by
    intro j hj
    exact aligned f (Op606Double.mirror hk' j) (by
      dsimp [Op606Double.mirror];have:=j.isLt;split <;> omega)
  have lost:=normalized F s _ al (by rw [self];exact lose)
  obtain ⟨z,Z,_⟩:=pk_free_middle_hole_loss_requires_near_triple G (by omega) hp F lost
  have next : F ⟨0,by omega⟩=f (s+1) := by
    apply congrArg f
    apply Fin.ext
    have o : (1:Fin k).val=1:=Nat.mod_eq_of_lt (by omega : 1<k)
    rw [Fin.val_add,o]
    dsimp [Op606Double.mirror,s]
    rw [Nat.mod_eq_of_lt (by omega)]
  have zz : G.Adj z (F s):=(Z _).mpr (.inr (.inl rfl))
  have zt : G.Adj z (F ⟨0,by omega⟩):=(Z _).mpr (.inl rfl)
  rw [self] at zz;rw [next] at zt
  exact ⟨large G hk hc hp f s rfl lose,z,zz,zt⟩

theorem close (hk : 8≤k) (hc : G.Connected) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G)
    (lose : ¬CopsCanWinFrom G (k-3) (block f) (f ⟨1,by omega⟩)) :
    ∃ F : SimpleGraph.cycleGraph k ↪g G, ∀ j, strong F j := by
  let a : Fin k:=⟨k-1,by omega⟩
  have valA (i : Fin k) : (i+a).val=if i.val=0 then k-1 else i.val-1 := by
    have:=i.isLt
    rw [Fin.val_add]
    dsimp [a];split
    · rw [Nat.mod_eq_of_lt (by omega)];omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  have o : (1:Fin k).val=1:=Nat.mod_eq_of_lt (by omega : 1<k)
  have inc (i : Fin k) (h : i.val≠0) : (i+1).val≠1 := by
    have:=i.isLt;rw [Fin.val_add,o]
    by_cases l : i.val+1<k
    · rw [Nat.mod_eq_of_lt l];omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  let L (H : SimpleGraph.cycleGraph k ↪g G):=¬CopsCanWinFrom G (k-3) (block H) (H ⟨1,by omega⟩)
  have step (H : SimpleGraph.cycleGraph k ↪g G) (h : L H) :
      ∃ F : SimpleGraph.cycleGraph k ↪g G, L F ∧ (∀ i, i.val≠1 → F i=H (i+a)) ∧
      ∀ j : Fin k, 2 ≤ j.val → strong H (j+a) → strong F j := by
    obtain ⟨y,Y,ly⟩:=pk_free_middle_hole_loss_requires_near_triple G (by omega) hp H h
    obtain ⟨F,_,agree,_,_,_,l⟩:=pk_free_middle_hole_near_loss_shifts_to_preceding_site G hc hk hp H y Y ly
    refine ⟨F,l,agree,?_⟩
    intro j hj heavy
    unfold strong
    rw [agree _ (by omega : j.val≠1), agree _ (inc j (by omega))]
    rw [show j+1+(⟨k-1,by omega⟩ : Fin k)=j+a+1 from add_right_comm j 1 a]
    exact heavy
  have run (n : Nat) : ∃ F : SimpleGraph.cycleGraph k ↪g G, L F ∧
      ∀ i, 1≤ i.val → i.val≤n → strong F i := by
    induction n with
    | zero => exact ⟨f,lose,by intro i h b;omega⟩
    | succ n ih =>
      obtain ⟨H,l,g⟩:=ih
      obtain ⟨F,l',_,carry⟩:=step H l
      refine ⟨F,l',?_⟩
      intro i hi h
      by_cases b : i.val=1
      · rw [show i=⟨1,by omega⟩ from Fin.ext b];exact start hk hc hp F l'
      apply carry i (by omega)
      apply g <;> rw [valA,if_neg (by omega : i.val≠0)] <;> omega
  obtain ⟨H,l,g⟩:=run k
  obtain ⟨F,l',agree,carry⟩:=step H l
  refine ⟨F,?_⟩
  intro j
  by_cases b : j.val=1
  · rw [show j=⟨1,by omega⟩ from Fin.ext b];exact start hk hc hp F l'
  by_cases c : j.val=0
  · have deg:=(g (j+a) (by rw [valA,if_pos c];omega) (j+a).isLt.le).1
    rw [←agree _ b] at deg
    obtain ⟨y,Y,_⟩:=pk_free_middle_hole_loss_requires_near_triple G (by omega) hp F l'
    have j1 : (j+1).val=1 := by rw [Fin.val_add,o,c,Nat.mod_eq_of_lt (by omega)]
    exact ⟨deg,y,(Y _).mpr (.inl c),(Y _).mpr (.inr (.inl j1))⟩
  apply carry j (by omega)
  exact g (j+a) (by rw [valA,if_neg c];omega) (j+a).isLt.le
end Op606Circuit

theorem pk_free_cop_bound_of_no_high_degree_k_hole_with_triangles_on_all_edges
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {k : Nat} [NeZero k] (hk : 8≤k) (hp : IsPkFree G k)
    (avoid : ¬∃ f : SimpleGraph.cycleGraph k ↪g G, ∀ i, 2*k-5 ≤ G.degree (f i) ∧
      ∃ z, G.Adj z (f i) ∧ G.Adj z (f (i+1))) :
    HasCopWinStrategy G (k-3) := by
  classical
  let claim (n : Nat) := ∀ (W : Type _) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W=n → H.Connected → IsPkFree H k →
    (¬∃ f : SimpleGraph.cycleGraph k ↪g H, ∀ i, Op606Circuit.strong f i) → HasCopWinStrategy H (k-3)
  have all (n : Nat) : claim n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ H _ size conn noPath absent
      by_contra lose
      have minimal (T : Set W) (proper : T≠Set.univ) (ct : (H.induce T).Connected) :
          HasCopWinStrategy (H.induce T) (k-3) := by
        have ne : ∃ x, x∉T := by by_contra! full; exact proper (Set.eq_univ_of_forall full)
        obtain ⟨x,hx⟩:=ne
        refine ih (Fintype.card T) (size ▸ Fintype.card_subtype_lt hx) T (H.induce T) rfl ct ?_ ?_
        · rintro ⟨f⟩
          exact noPath ⟨f.trans (SimpleGraph.Embedding.induce T)⟩
        rintro ⟨f,good⟩
        apply absent
        refine ⟨f.trans (SimpleGraph.Embedding.induce T),?_⟩
        intro i
        obtain ⟨d,z,p,q⟩:=good i
        exact ⟨d.trans (Op606High.degree_sub H T (f i)),z.val,p,q⟩
      let x:=conn.nonempty.some
      have neighbor : ∃ b,H.Adj x b := by
        by_contra! isolated
        apply lose
        refine ⟨fun _ => x,fun r => .capture _ _ ⟨⟨0,by omega⟩,?_⟩⟩
        have back {y z} (p : H.Walk y z) (eq : y=x) : y=z := by
          cases p with
          | nil => rfl
          | cons e _ => exact (isolated _ (eq ▸ e)).elim
        exact back (conn x r).some rfl
      obtain ⟨b,ab⟩:=neighbor
      obtain ⟨f,s,hs,_,_,C,al,lost⟩:=
        pk_free_minimal_cop_counterexample_losing_hole_through_every_edge H conn (by omega)
          noPath lose minimal x b ab
      have L:=Op606Circuit.normalized f s C al lost
      rw [show s=⟨1,by omega⟩ from Fin.ext hs] at L
      exact absent (Op606Circuit.close hk conn noPath f L)
  exact all (Fintype.card V) V G rfl hc hp avoid
