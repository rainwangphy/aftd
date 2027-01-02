import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedPrices
import AFTD.Kb.GameTheoryEconomics.EfxTwinTwoSparesPrivate
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeHighSets
import AFTD.Kb.GameTheoryEconomics.EfxTwinExteriorCap
import AFTD.Kb.GameTheoryEconomics.EfxTwinHighSeat
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive

/-!
# efx_twin_high_seat_with_spare

Topic: fair_division   Node: 07387f8c47ce

Provenance: helper lemma. OP-7, IN-3967. At the original three reserves in the private branch, combine efx_twin_three_high_sets with efx_twin_shared_prices. This step uses failure for the five complete rows.

Use the three positive additive helper rows and the Returns hypotheses of efx_twin_shared_deletions. The goods partition into R,A,B,T. In each row let τ denote the largest value of a deletion, zero on the empty set. Returning T, A or B to R gives respective floors max(τ(A),τ(B)), max(T,τ(B)), max(T,τ(A)). In each row F is the highest of the three floors, L the lowest, M the highest full value of A,B,T. A deletion of A beats B and T in one row, a deletion of B beats A and T in a second row, and T beats A and B in the third. No return allows a complete EFX allocation or a partial EFX witness at its stated floors. A witness requires a holder weakly preferring her own seat to a second seat which pays her floor and covers all deletions of the third. Two further agents have the same positive additive row w. Three disjoint sets are free when two of the three helpers can divide their complement in mutual EFX covering all deletions of the three. No free triple has all three w-values above w(T). The sets A,B are clean, meaning above w(T) with all deletions at most w(T). Suppose complete EFX for the five agents fails. Let X,Y be disjoint parts of R leaving some good unused. Suppose w(X) exceeds w(T) and j can hold Y at F covering the deletions of X. Then X is clean, exactly one good remains unused, and both remaining helpers i,k can take X in mutual EFX at F beside j on Y. For distinct goods x,y of X, the following hold for (i,k,x) and with the roles changed to (k,i,y). The pair i on X minus x and j on Y is shortest among their mutual EFX pairs strictly above F on R. The first seat pays i strictly above M. Each deletion of either seat leaves at most F for its holder. The missing helper k values both whole seats below L. Helper j values X minus x below F.
-/

set_option maxHeartbeats 1600000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T A B J X Y L : Bag m} {i j k : I} {g : Fin m}

lemma Insists.above (z : Insists (u i) L T J A B) :
    ∃ x ∈ J, peaks u A B T i < EfxTwin.V (u i) (J.erase x) ∧
      ∀ t ∈ L, EfxTwin.V (u i) (L.erase t) < EfxTwin.V (u i) (J.erase x) := by
  obtain ⟨x,h,p,s⟩ := z
  rw [max_left_comm, max_comm (EfxTwin.V (u i) T)] at p
  exact ⟨x,h,p,s⟩

lemma oppose (hu : ∀ i, Pos (u i)) (priv : Private u A B T)
    (d : i ≠ k) :
    ¬ (Insists (u i) L T A B J ∧ Insists (u k) L T A B J) ∧
    ¬ (Insists (u i) L T B A J ∧ Insists (u k) L T B A J) := by
  obtain ⟨a,b,c,abc,pa,pb,pc⟩ := peakSeats hu priv
  have one {r : I} (z : Insists (u r) L T A B J) : r = a := by
    obtain ⟨x,-,lt,-⟩ := z
    have up := lt.trans_le ((sm (hu r)).monotone (erase_subset _ _))
    rcases EfxThird.all3 abc.1 abc.2.1 abc.2.2 r with h|h|h
    · exact h
    · subst r
      exact ((max_lt_iff.mp (max_lt_iff.mp up).2).1.not_ge ((le_max_left _ _).trans pb)).elim
    subst r
    exact ((max_lt_iff.mp up).1.not_ge ((le_max_left _ _).trans pc)).elim
  have two {r : I} (z : Insists (u r) L T B A J) : r = b := by
    obtain ⟨x,-,lt,-⟩ := z
    have up := lt.trans_le ((sm (hu r)).monotone (erase_subset _ _))
    rcases EfxThird.all3 abc.1 abc.2.1 abc.2.2 r with h|h|h
    · subst r
      exact ((max_lt_iff.mp (max_lt_iff.mp up).2).1.not_ge
        (((le_max_left _ _).trans (le_max_right _ _)).trans pa)).elim
    · exact h
    subst r
    exact ((max_lt_iff.mp up).1.not_ge (((le_max_left _ _).trans (le_max_right _ _)).trans pc)).elim
  exact ⟨fun z => d ((one z.1).trans (one z.2).symm),fun z => d ((two z.1).trans (two z.2).symm)⟩

lemma twoDemands (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (reg : Region R A B T)
    (priv : Private u A B T) (no : ¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (cj : Clean w T J) (jy : OK (u j) Y J A B T) (sub : J ∪ Y ⊆ R) (xy : Disjoint J Y)
    (gg : g ∈ R \ (J ∪ Y)) (ij : i ≠ j) : Insists (u i) (R \ J) T J A B := by
  obtain ⟨-,e,gl,ys⟩ := spareSplit reg sub xy gg
  obtain ⟨jl,-⟩ := paidCut hu hw cap ca.1 cb.1 cj.1 e gl ys jy
  obtain ⟨a,b,c,d,-,out⟩ := (efx_twin_three_high_sets hu hw cap ca cb cj e jl).resolve_left no
  have ban := oppose (L:=R \ J) (J:=J) hu priv d.2.1
  have won := (out.resolve_left ban.1).resolve_left ban.2
  have nj {r : I} (z : Insists (u r) (R \ J) T J A B) : r ≠ j := by
    intro eq
    subst r
    obtain ⟨x,h,-,p⟩ := z
    exact (p g gl).not_ge ((jy.1 _ h).trans ((sm (hu j)).monotone ys))
  rcases EfxThird.all3 (nj won.1) d.2.1 (nj won.2).symm i with eq|eq|eq
  · exact eq.symm ▸ won.1
  · exact (ij eq).elim
  exact eq.symm ▸ won.2

lemma fromDemand (hu : ∀ i, Pos (u i)) (z : Insists (u i) (R \ J) T J A B)
    (ys : Y ⊆ (R \ J).erase g) (gl : g ∈ R \ J) :
    ∃ x ∈ J, peaks u A B T i < EfxTwin.V (u i) (J.erase x) ∧
      EfxTwin.V (u i) Y < EfxTwin.V (u i) (J.erase x) := by
  obtain ⟨x,h,gt,win⟩ := z.above
  exact ⟨x,h,gt,((sm (hu i)).monotone ys).trans_lt (win g gl)⟩


lemma seatShared (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (hw : Pos w) (cap : Cap u w (EfxTwin.V w T)) (ca : Clean w T A) (cb : Clean w T B)
    (reg : Region R A B T) (priv : Private u A B T) (no : ¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (d : Apart i j k) (cj : Clean w T J)
    (jy : Take u (highest u A B T) j Y J) (sub : J ∪ Y ⊆ R) (xy : Disjoint J Y)
    (gg : g ∈ R \ (J ∪ Y)) : Shared u (highest u A B T) R J Y i k j := by
  obtain ⟨-,-,gl,ys⟩ := spareSplit reg sub xy gg
  obtain ⟨a,b⟩ := (payCosts (h.pos j) ((sm (h.pos j)).monotone (empty_subset Y))).mp
    ((costPay j).trans jy.1)
  have ok : OK (u j) Y J A B T :=
    ⟨jy.2,a,b,pass_le (h.pos j) ((highPay j).trans jy.1)⟩
  have body {r : I} (ne : r ≠ j) : Take u (highest u A B T) r J Y := by
    obtain ⟨x,-,gt,hi⟩ := fromDemand h.pos
      (twoDemands h.pos hw cap ca cb reg priv no cj ok sub xy gg ne) ys gl
    have inc := (sm (h.pos r)).monotone (erase_subset x J)
    exact ⟨(h.cap r).trans (gt.le.trans inc),pass_le (h.pos r) (hi.le.trans inc)⟩
  exact ⟨⟨d.2.1,d.1,d.2.2.symm⟩,xy,sub,⟨g,gg⟩,body d.1,body d.2.2.symm,jy⟩
end EfxSpare
open EfxSpare Finset EfxTwin EfxThreeFree

theorem efx_twin_high_seat_with_spare {m : ℕ} {u : Rows m} {w : Row m} {R T A B X Y : Bag m} {i j k : I} {g : Fin m}
    (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (reg : Region R A B T)
    (priv : Private u A B T) (no : ¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (shut : ¬ Opening u R A B T) (d : Apart i j k)
    (high : EfxTwin.V w T < EfxTwin.V w X) (pay : Take u (highest u A B T) j Y X)
    (sub : X ∪ Y ⊆ R) (xy : Disjoint X Y) (gg : g ∈ R \ (X ∪ Y)) :
    Clean w T X ∧ R \ (X ∪ Y) = {g} ∧ Shared u (highest u A B T) R X Y i k j ∧
    ∃ x y, x ≠ y ∧ TrimReceipt u R A B T X Y i j k x ∧ TrimReceipt u R A B T X Y k j i y := by
  obtain ⟨J,s,cj⟩ := selectClean high
  have jy : Take u (highest u A B T) j Y J := ⟨pay.1,pass_shrink (h.pos j) pay.2 Subset.rfl s⟩
  have inc := union_subset_union s (Subset.refl Y)
  have gg' : g ∈ R \ (J ∪ Y) := mem_sdiff.mpr ⟨(mem_sdiff.mp gg).1,fun t => (mem_sdiff.mp gg).2 (inc t)⟩
  have both := seatShared h hw cap ca cb reg priv no d cj jy (inc.trans sub) (xy.mono_left s) gg'
  obtain ⟨one,rest⟩ := efx_twin_shared_prices h reg priv shut both
  have only : R \ (J ∪ Y) = {g} := by
    obtain ⟨z,e⟩ := card_eq_one.mp one
    rw [e,mem_singleton] at gg'
    exact e.trans (by rw [gg'])
  have eq : J = X := by
    refine Subset.antisymm s ?_
    intro x hx
    by_contra bad
    have xr := sub (mem_union_left Y hx)
    have spare : x ∈ R \ (J ∪ Y) := mem_sdiff.mpr ⟨xr,fun t => (mem_union.mp t).elim bad (disjoint_left.mp xy hx)⟩
    rw [only,mem_singleton] at spare
    subst x
    exact (mem_sdiff.mp gg).2 (mem_union_left _ hx)
  subst J
  exact ⟨cj,only,both,rest⟩
