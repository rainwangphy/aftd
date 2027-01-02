import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxThreeSmallDeletionCompletion
import AFTD.Kb.GameTheoryEconomics.EfxThreeSpareShape
import AFTD.Kb.GameTheoryEconomics.EfxTwinExteriorSize
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction

/-!
# efx_twin_five_exterior

Topic: fair_division   Node: 3f04f110e00b

Provenance: helper lemma. OP-7, IN-3999. Size obstruction toward efx_twin_minimum_return from efx_three_small_deletion_completion and efx_twin_exterior_size.

Use the three positive additive helper rows and Returns hypotheses of efx_twin_shared_deletions with F the highest of the three return floors and M the highest full reserve value. Any prescribed pair can divide R in mutual EFX strictly above M. A deletion of A beats full B and T in one row, a deletion of B beats A and T in another, and T beats both full A and full B in the third. If R has five goods then T contains at least three.
-/

set_option maxHeartbeats 1200000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree EfxShape
variable {m : ℕ} {u : Rows m} {R T A B D X Y Z : Bag m} {F M : I → ℝ} {i j k : I}

lemma sevenPaid (hu : ∀ i, Pos (u i)) (d : Apart i j k)
    (sz : D.card = 7) (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (sx : X ⊆ D) (sy : Y ⊆ D) (sz' : Z ⊆ D)
    (cx : X.card = 2) (cy : Y.card = 2) (cz : Z.card = 2)
    (ix : F i ≤ EfxTwin.V (u i) X) (jy : F j ≤ EfxTwin.V (u j) Y) (kz : F k ≤ EfxTwin.V (u k) Z)
    (ai : ∀ a ∈ D, u i a ≤ EfxTwin.V (u i) X)
    (aj : ∀ a ∈ D, u j a ≤ EfxTwin.V (u j) Y)
    (ak : ∀ a ∈ D, u k a ≤ EfxTwin.V (u k) Z) :
    Complete u F D := by
  let P := fun l : I => if l = i then X else if l = j then Y else Z
  have pi : P i = X := by simp [P]
  have pj : P j = Y := by simp [P,d.1.symm]
  have pk : P k = Z := by simp [P,d.2.1.symm,d.2.2.symm]
  have all := EfxThird.all3 d.1 d.2.1 d.2.2
  let G := fun l => EfxTwin.V (u l) (P l)
  have le (l) : F l ≤ G l := by
    unfold G
    rcases all l with e|e|e
    · rwa [e,pi]
    · rwa [e,pj]
    rwa [e,pk]
  have start : Fit u D G P := by
    refine ⟨?_,?_,fun _ => le_rfl⟩
    · intro a b ab
      rcases all a with e|e|e <;> rcases all b with f|f|f <;>
        simp only [e,f,pi,pj,pk] <;> (first | exact (ab (e.trans f.symm)).elim | exact xy | exact xz | exact yz | exact xy.symm | exact xz.symm | exact yz.symm)
    intro a
    rcases all a with e|e|e
    · rwa [e,pi]
    · rwa [e,pj]
    rwa [e,pk]
  have c (l) : (P l).card = 2 := by
    rcases all l with e|e|e
    · rwa [e,pi]
    · rwa [e,pj]
    rwa [e,pk]
  have count : D.card = (∑ l, (P l).card) + 1 := by simp [sz,c,I]
  have low (a b : I) (W : Bag m) (s : W ⊆ D) (w : W.card < (P b).card) :
      EfxTwin.V (u a) W ≤ G a := by
    rw [c] at w
    by_cases em : W = ∅
    · rw [em];exact (sm (hu a)).monotone (empty_subset _)
    obtain ⟨g,rfl⟩ := card_eq_one.mp (show W.card = 1 by
      have := card_pos.mpr (nonempty_iff_ne_empty.mpr em)
      omega)
    rw [vOne]
    have gd := singleton_subset_iff.mp s
    unfold G
    rcases all a with e|e|e
    · rw [e,pi]; exact ai _ gd
    · rw [e,pj]; exact aj _ gd
    rw [e,pk]; exact ak _ gd
  obtain ⟨a,b,c,U,V,W,e,t,l,r,z,h1,h2,h3,h4,h5,h6⟩ :=
    efx_three_small_deletion_completion u D G P hu start count low
  exact ⟨a,b,c,U,V,W,e,t,l,r,z,⟨(le a).trans h1.1,h1.2⟩,h2,
    ⟨(le b).trans h3.1,h3.2⟩,h4,⟨(le c).trans h5.1,h5.2⟩,h6⟩

lemma Returns.fivePairs (h : Returns u F M R T) (size : R.card = 5)
    (pr : Prescribed u M R) (d : Apart i j k) (ni : ¬ Atom u F R i) (nj : ¬ Atom u F R j) :
    ∃ X Y, Duo u M R X Y i j ∧ X.card = 2 ∧ Y.card = 2 ∧
      EfxTwin.V (u k) X < F k ∧ EfxTwin.V (u k) Y < F k := by
  obtain ⟨X,Y,s,sp,-,-,-,-,-,kx,ky⟩ := h.pair d (pr i j d.1)
  have ix := h.tooSmall ni (subset_union_left.trans s.1.sub) s.1.ix
  have jy := h.tooSmall nj (subset_union_right.trans s.1.sub) s.1.jy
  have pos := card_pos.mpr sp
  rw [card_sdiff_of_subset s.1.sub,card_union_of_disjoint s.1.xy] at pos
  exact ⟨X,Y,s.1,by omega,by omega,kx,ky⟩

lemma Returns.fivePlusTwo (h : Returns u F M R T) (size : R.card = 5)
    (pr : Prescribed u M R) (two : T.card = 2) (active : ∃ k, F k ≤ EfxTwin.V (u k) T) : False := by
  have tot : (R ∪ T).card = 7 := by rw [card_union_of_disjoint h.dt,size,two]
  have safe (i) (n : ¬ Atom u F R i) (a) (ha : a ∈ R ∪ T) : u i a ≤ F i := by
    rcases mem_union.mp ha with ar|at'
    · exact le_of_not_ge fun pay => n ⟨a,ar,pay⟩
    exact (incOne (h.pos i) at').trans (h.below i)
  have choose : ∃ i j k, Apart i j k ∧ ¬ Atom u F R i ∧ ¬ Atom u F R j ∧
      (Atom u F R k ∨ F k ≤ EfxTwin.V (u k) T) := by
    by_cases ex : ∃ k, Atom u F R k
    · obtain ⟨k,a⟩ := ex
      obtain ⟨i,j,d⟩ := aroundIndex k
      exact ⟨i,j,k,d,fun b => (by have := h.atMostFour pr d.2.1 b a; omega),
        fun b => (by have := h.atMostFour pr d.2.2 b a; omega),.inl a⟩
    obtain ⟨k,e⟩ := active
    obtain ⟨i,j,d⟩ := aroundIndex k
    exact ⟨i,j,k,d,fun b => ex ⟨_,b⟩,fun b => ex ⟨_,b⟩,.inr e⟩
  obtain ⟨i,j,k,d,ni,nj,alt⟩ := choose
  obtain ⟨X,Y,p,cx,cy,kx,ky⟩ := h.fivePairs size pr d ni nj
  have sx := subset_union_left.trans p.sub
  have sy := subset_union_right.trans p.sub
  have ix := (h.cap i).trans p.ix.le
  have jy := (h.cap j).trans p.jy.le
  have aX := fun a ha => (safe i ni a ha).trans ix
  have aY := fun a ha => (safe j nj a ha).trans jy
  have xt := h.dt.mono_left sx
  have yt := h.dt.mono_left sy
  apply h.nc
  by_cases ak : Atom u F R k
  · obtain ⟨g,fav,pay⟩ := ak.best
    obtain ⟨b,bt⟩ := card_pos.mp (show 0 < T.card by omega)
    have gb : g ≠ b := fun e => disjoint_left.mp h.dt fav.1 (e.symm ▸ bt)
    have gx : g ∉ X := fun t => kx.not_ge (pay.trans (incOne (h.pos k) t))
    have gy : g ∉ Y := fun t => ky.not_ge (pay.trans (incOne (h.pos k) t))
    have grow := incOne (f:=u k) (X:={g,b}) (h.pos k) (mem_insert_self _ _)
    refine sevenPaid h.pos d tot p.xy (disjoint_insert_right.mpr
      ⟨gx,disjoint_singleton_right.mpr (fun t => disjoint_left.mp xt t bt)⟩)
      (disjoint_insert_right.mpr ⟨gy,disjoint_singleton_right.mpr (fun t => disjoint_left.mp yt t bt)⟩)
      (sx.trans subset_union_left) (sy.trans subset_union_left)
      (insert_subset (mem_union_left _ fav.1) (singleton_subset_iff.mpr (mem_union_right _ bt)))
      cx cy (by simp [gb]) ix jy (pay.trans grow) aX aY ?_
    intro a ha
    rcases mem_union.mp ha with ar|at'
    · exact (fav.2 _ ar).trans grow
    exact (incOne (h.pos k) at').trans ((h.below k).trans (pay.trans grow))
  have pay := alt.resolve_left ak
  exact sevenPaid h.pos d tot p.xy xt yt (sx.trans subset_union_left) (sy.trans subset_union_left)
    subset_union_right cx cy two ix jy pay aX aY (fun a e => (safe k ak a e).trans pay)

end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_five_exterior {m : ℕ} {u : Rows m} {R T A B : Bag m}
    (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (pr : Prescribed u (peaks u A B T) R) (priv : Private u A B T)
    (size : R.card = 5) : 3 ≤ T.card := by
  obtain ⟨a,b,c,d,x,y,win⟩ := priv
  have act : highest u A B T c ≤ EfxTwin.V (u c) T :=
    max_le le_rfl (max_le ((h.priceBound c A).trans (max_lt_iff.mp win).1.le)
      ((h.priceBound c B).trans (max_lt_iff.mp win).2.le))
  have lo := h.reserveSize pr
  exact le_of_not_gt fun t => h.fivePlusTwo size pr (by omega) ⟨c,act⟩
