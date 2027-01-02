import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfMinimumReturn
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion

/-!
# efx_twin_common_seat

Topic: fair_division   Node: ab1dea14e7f9

Provenance: helper lemma. OP-7, IN-3999. Mixed return test toward efx_twin_minimum_return. Reuse the balance argument of efx_one_active_minimal_pair and the minimal choice of efx_spare_pair_reduction. Compare arXiv:2612.45371 Lemma A.8.

Under the Returns hypotheses of efx_twin_shared_deletions take a shortest prescribed pair of exterior seats X,Y strictly above the higher prices M. No subset of the remaining exterior goods and T whose deletions both holders cover pays F to all three helpers. In the proof, when a candidate S pays the missing helper and one holder, the other holder must prefer a deletion from the entire complement outside S and her own seat.
-/

set_option maxHeartbeats 1200000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree EfxTwoSpare
variable {m : ℕ} {u : Rows m} {D R T X Y Z A B S : Bag m} {F M : I → ℝ} {i j k : I}

lemma forceHalf (hu : ∀ r, Pos (u r)) (closed : ¬ OpenMarket u F (S ∪ D))
    (d : Apart i j k) (sd : Disjoint S D) (xy : Disjoint X Y) (xd : X ⊆ D) (yd : Y ⊆ D)
    (isx : Take u F i S Y) (ksy : Take u F k S Y)
    (ix : Take u F i X S) (iy : Pass (u i) X Y) (jy : Take u F j Y S) :
    2 * EfxTwin.V (u j) Y < EfxTwin.V (u j) D ∧ EfxTwin.V (u i) D < 2 * rate u F i S ∧
    EfxTwin.V (u k) D < 2 * rate u F k S ∧ ¬ Pass (u j) Y (D \ Y) := by
  have d' : Apart i k j := ⟨d.2.1,d.1,d.2.2.symm⟩
  have nw : ¬ Witness u F (S ∪ D) := fun e => closed (.inl e)
  have nc : ¬ Complete u F (S ∪ D) := fun e => closed (.inr e)
  let W := D \ Y
  have wy : Split D W Y := ⟨sdiff_disjoint,sdiff_union_of_subset yd⟩
  have wd : W ⊆ D := sdiff_subset
  have rej : ¬ Pass (u j) Y W := by
    intro low
    have ok : Pass (u k) S W := by
      intro g hg
      by_contra! lt
      obtain ⟨H,hw,win,l,-⟩ := firstChoice (i:=i) (j:=k) hu (Or.inr lt.le)
      have hw' := hw.trans (erase_subset _ _)
      have hy := wy.1.mono_left hw'
      have hs := (sd.mono_right (hw'.trans wd)).symm
      have all : H ∪ S ∪ Y ⊆ S ∪ D := union_subset (union_subset
        ((hw'.trans wd).trans subset_union_right) subset_union_left) (yd.trans subset_union_right)
      have jh := pass_shrink (hu j) low Subset.rfl hw'
      apply nw
      rcases win with e|e
      · exact ⟨i,k,j,H,S,Y,d',hs,hy,sd.mono_right yd,all,e,isx,ksy,l.2,jy,jh⟩
      exact ⟨k,i,j,H,S,Y,⟨d.2.1.symm,d.2.2.symm,d.1⟩,hs,hy,sd.mono_right yd,
        all,e,ksy,isx,l.1,jy,jh⟩
    have xw : X ⊆ W := subset_sdiff.mpr ⟨xd,xy⟩
    have inc := (sm (hu i)).monotone xw
    have eq : W ∪ Y ∪ S = S ∪ D := by rw [wy.2,union_comm]
    exact nc ⟨i,j,k,W,Y,S,d,wy.1,(sd.mono_right wd).symm,(sd.mono_right yd).symm,eq,
      ⟨ix.1.trans inc,fun g hg => (iy g hg).trans inc⟩,fun g hg => (ix.2 g hg).trans inc,
      ⟨jy.1,low⟩,jy.2,⟨ksy.1,ok⟩,ksy.2⟩
  have high : EfxTwin.V (u j) Y < EfxTwin.V (u j) W :=
    lt_of_not_ge (fun h => rej (pass_le (hu j) h))
  exact ⟨by linarith only [wy.sum (u j),high],
    cutterBound hu nw nc d' sd wy.rev isx ksy jy high.le,
    cutterBound hu nw nc ⟨d.2.1.symm,d.2.2.symm,d.1⟩ sd wy.rev ksy isx jy high.le,rej⟩

lemma commonSeat (hu : ∀ r, Pos (u r)) (d : Apart i j k)
    (xy : Disjoint X Y) (xs : Disjoint X S) (ys : Disjoint Y S) (sub : X ∪ Y ∪ S ⊆ D)
    (ix : Take u F i X S) (jy : Take u F j Y S)
    (pay : ∀ r, F r ≤ EfxTwin.V (u r) S)
    (iy : EfxTwin.V (u i) Y ≤ F i) (jx : EfxTwin.V (u j) X ≤ F j)
    (kx : EfxTwin.V (u k) X ≤ F k) (ky : EfxTwin.V (u k) Y ≤ F k) :
    OpenMarket u F D := by
  by_contra shut
  have part := sub
  rw [union_subset_iff,union_subset_iff] at part
  have sd : Disjoint S (D \ S) := disjoint_left.mpr fun _ h t => (mem_sdiff.mp t).2 h
  have cl : ¬ OpenMarket u F (S ∪ (D \ S)) := by rwa [union_comm,sdiff_union_of_subset part.2]
  have xd : X ⊆ D \ S := subset_sdiff.mpr ⟨part.1.1,xs⟩
  have yd : Y ⊆ D \ S := subset_sdiff.mpr ⟨part.1.2,ys⟩
  have left := forceHalf hu cl d sd xy xd yd
    ⟨pay i,pass_le (hu i) (iy.trans (pay i))⟩ ⟨pay k,pass_le (hu k) (ky.trans (pay k))⟩
    ix (pass_le (hu i) (iy.trans ix.1)) jy
  have e : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  have right := forceHalf hu cl e sd xy.symm yd xd
    ⟨pay j,pass_le (hu j) (jx.trans (pay j))⟩ ⟨pay k,pass_le (hu k) (kx.trans (pay k))⟩
    jy (pass_le (hu j) (jx.trans jy.1)) ix
  have h := (canPay hu).mp ix
  linarith only [left.2.1,right.1,h]

end EfxSpare
open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_common_seat {m : ℕ} {u : Rows m} {R T X Y S : Bag m}
    {F M : I → ℝ} {i j k : I} (h : Returns u F M R T)
    (d : Apart i j k) (s : Shortest u M R X Y i j)
    (sub : S ⊆ (R ∪ T) \ (X ∪ Y)) (px : Pass (u i) X S) (py : Pass (u j) Y S) :
    ∃ r, EfxTwin.V (u r) S < F r := by
  by_contra! high
  have xs : Disjoint X S := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (sub b)).2 (mem_union_left _ a)
  have ys : Disjoint Y S := disjoint_left.mpr fun _ a b => (mem_sdiff.mp (sub b)).2 (mem_union_right _ a)
  have inside := union_subset (s.1.sub.trans (show R ⊆ R ∪ T from subset_union_left))
    (sub.trans sdiff_subset)
  obtain ⟨kx,ky⟩ := s.missing h d
  have iy := s.flip.cross h ⟨d.1.symm,d.2.2,d.2.1⟩
  exact (commonSeat h.pos d s.1.xy xs ys inside ⟨(s.1.first h).1,px⟩ ⟨(s.1.flip.first h).1,py⟩
    high iy.le (s.cross h d).le kx.le ky.le).elim h.nw h.nc
