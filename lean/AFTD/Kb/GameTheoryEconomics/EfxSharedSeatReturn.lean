import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMustSplit
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_shared_seat_return

Topic: fair_division   Node: 1dd02326f5cd

Provenance: helper lemma. OP-7, IN-3918. Use efx_one_active_minimal_pair and efx_spare_pair_reduction. The comparison uses two different reserves, only one of which needs omission. Compare arXiv:2612.45371, Lemmas C.9 and C.16.

Let three helpers i,j,k have positive additive values and floors F. Two reserves S and T are each disjoint from the outside set R. Suppose that whenever any two helpers hold disjoint parts of R in mutual EFX meeting their floors, for every unused good g in R at least one holder fails a deletion comparison against T with g added. Suppose also there is no witness at F on R together with T. A witness is a partial EFX assignment meeting all floors in which some helper weakly prefers her own seat to a second one that itself pays her floor and covers all deletions of the third. Let X,Y be disjoint subsets of R leaving at least one good unused. Helper k can take Y and either i or j can take X in mutual EFX at their floors. Suppose every deletion of X is worth at most her floor to i, whereas both S and all of R outside X meet her floor. Then there is a complete EFX allocation at F or a witness at F on R together with S.
-/

set_option maxHeartbeats 900000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {R S X Y : Bag m} {i j k : I}

lemma outsideAtReserve (hu : ∀ r, Pos (u r)) (rs : Disjoint R S)
    (nw : ¬ Witness u F (R ∪ S)) (nc : ¬ Complete u F (R ∪ S))
    (d : Apart i j k) (xy : Disjoint X Y) (s : X ∪ Y ⊆ R)
    (ix : Take u F i X Y) (jx : Take u F j X Y) (ky : Take u F k Y X)
    (lo : rate u F i X ≤ EfxTwin.V (u i) S) (ly : EfxTwin.V (u i) Y ≤ EfxTwin.V (u i) S) :
    EfxTwin.V (u i) (R \ X) < rate u F i X := by
  let D := (R ∪ S) \ X
  let Z := D \ Y
  have xr : X ⊆ R := subset_union_left.trans s
  have yd : Y ⊆ D := subset_sdiff.mpr
    ⟨(subset_union_right.trans s).trans subset_union_left,xy.symm⟩
  have sz : S ⊆ Z := subset_sdiff.mpr
    ⟨subset_sdiff.mpr ⟨subset_union_right,(rs.mono_left xr).symm⟩,
      (rs.mono_left (subset_union_right.trans s)).symm⟩
  have cut : Split D Y Z :=
    ⟨disjoint_sdiff_self_right,union_sdiff_of_subset yd⟩
  have eq : X ∪ D = R ∪ S := union_sdiff_of_subset (xr.trans subset_union_left)
  have xs : Disjoint X D := disjoint_sdiff_self_right
  rw [← eq] at nw nc
  by_cases w : EfxTwin.V (u k) Y ≤ EfxTwin.V (u k) Z
  · have low := cutterBound hu nw nc d xs cut ix jx ky w
    have split : Split D (R \ X) S := by
      refine ⟨rs.mono_left sdiff_subset,?_⟩
      simp only [D,Finset.ext_iff,mem_union,mem_sdiff,subset_iff,disjoint_left] at xr rs ⊢
      grind
    rw [← split.sum] at low
    linarith only [low,lo]
  have zd : Z ⊆ D := sdiff_subset
  have xz := xs.mono_right zd
  have light := (EfxTwoSpare.compareLight hu nw d xy xz cut.1 subset_union_left
    (yd.trans subset_union_right) (zd.trans subset_union_right) ix jx ky
    (fun H hz _ => ((sm (hu k)).monotone hz).trans (le_of_not_ge w))).1
  have iz : Take u F i Z X := (canPay hu).mpr (lo.trans ((sm (hu i)).monotone sz))
  have tot : Z ∪ X ∪ Y = X ∪ D := by rw [union_comm Z X,union_assoc,cut.rev.2]
  exact (nc ⟨i,j,k,Z,X,Y,d,xz.symm,cut.1.symm,xy,tot,iz,
    pass_le (hu i) (ly.trans ((sm (hu i)).monotone sz)),⟨jx.1,light.2⟩,
    jx.2,⟨ky.1,pass_le (hu k) (le_of_not_ge w)⟩,ky.2⟩).elim

end EfxSpare

open EfxTwin EfxThreeFree EfxSpare Finset

theorem efx_shared_seat_return {m : ℕ} {u : Rows m} {F : I → ℝ}
    {R S T X Y : Bag m} {i j k : I} {g : Fin m}
    (hu : ∀ r, Pos (u r)) (rs : Disjoint R S) (rt : Disjoint R T)
    (om : Omit u F R T) (wt : ¬ Witness u F (R ∪ T))
    (d : Apart i j k) (xy : Disjoint X Y) (s : X ∪ Y ⊆ R)
    (gg : g ∈ R \ (X ∪ Y))
    (ix : Take u F i X Y) (jx : Take u F j X Y) (ky : Take u F k Y X)
    (low : price (u i) ∅ X ≤ F i) (high : F i ≤ EfxTwin.V (u i) S)
    (rest : F i ≤ EfxTwin.V (u i) (R \ X)) :
    Complete u F (R ∪ S) ∨ Witness u F (R ∪ S) := by
  by_contra! bad
  have e : rate u F i X = F i := max_eq_left low
  have yi : EfxTwin.V (u i) Y < F i := by
    by_contra! aff
    have iy : Take u F i Y X := (canPay hu).mpr (e.trans_le aff)
    exact EfxOneSpare.oneSpare hu rt wt om (show Apart i k j from ⟨d.2.1,d.1,d.2.2.symm⟩)
      xy s gg ix ky (.inl jx) (.inr jx) (.inl iy)
  exact (outsideAtReserve hu rs bad.2 bad.1 d xy s ix jx ky
    (e.trans_le high) (yi.le.trans high)).not_ge (e.trans_le rest)
