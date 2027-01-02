import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinHighSeat
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_twin_exterior_cap

Topic: fair_division   Node: 80731b3d9492

Provenance: helper lemma. OP-7, IN-3967. A sufficient condition for five-agent EFX in the private branch of efx_twin_private_markets. Use the cut of efx_twin_high_seat and finish with the twins on T and a clean subset of X.

There are three positive additive helper rows and two copies of a positive additive row w. R,A,B,T partition all goods. Call three sets free if two different helpers can divide their complement in mutual EFX covering each deletion of all three sets. No free triple is entirely above K=w(T) for w. Both A,B are above K. The peak M of a row means its largest full value for A,B,T. Let X,Y be disjoint subsets of R with w(X)>K and one helper j passing all deletion comparisons at Y against X,A,B,T. Assume w values every deletion of A or B at most at K. There are distinct supporters a,b,c. Row a values a deletion of A above both full B and full T, b a deletion of B above full A and full T, and c full T above full A and full B. Every deletion of X is worth at most M to each helper in her own row. Then the five agents have a complete EFX allocation. No spare or blocking assumption is needed.
-/

set_option maxHeartbeats 1200000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T A B X Y L : Bag m} {i j k a b c : I}

lemma guardHigh (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (cx : Clean w T X)
    (e : Pack L T A B X) (d : Apart a b c)
    (pa : peaks u A B T a ≤ EfxTwin.V (u a) A)
    (pb : peaks u A B T b ≤ EfxTwin.V (u b) B)
    (pc : peaks u A B T c ≤ EfxTwin.V (u c) T)
    (cheap : ∀ i g, g ∈ X → EfxTwin.V (u i) (X.erase g) ≤ peaks u A B T i)
    (jl : OK (u j) L T A B X) :
    Solved u w := by
  have seat {r : I} {Z : Bag m} (high : peaks u A B T r ≤ EfxTwin.V (u r) Z) :
      Covers (u r) Z A B X :=
    ⟨pass_le (hu r) ((le_max_left _ _).trans high),
     pass_le (hu r) (((le_max_left _ _).trans (le_max_right _ _)).trans high),
     fun _ h => (cheap r _ h).trans high⟩
  have paid : OK (u c) L T A B X ∧
      ∀ r, r ≠ c → ∀ g ∈ L, EfxTwin.V (u r) (L.erase g) ≤ peaks u A B T r := by
    by_cases tl : Pass (u c) T L
    · have no (r : I) (ne : r ≠ c) (ok : OK (u r) L T A B X) : False :=
        cap A B X ⟨r,c,L,T,ne,e,ok,tl,seat pc⟩ ca.1 cb.1 cx.1
      have eq : j = c := Classical.byContradiction fun ne => no j ne jl
      refine ⟨eq ▸ jl,?_⟩
      intro r ne g gl
      by_contra! up
      have high := up.le.trans ((sm (hu r)).monotone (erase_subset _ _))
      exact no r ne ⟨pass_le (hu r) (((le_max_right _ _).trans (le_max_right _ _)).trans high),seat high⟩
    unfold Pass at tl
    push Not at tl
    obtain ⟨g,gl,ge⟩ := tl
    have he := pc.trans ge.le
    have old : OK (u c) (L.erase g) X A B T :=
      ⟨(seat he).2.2,(seat he).1,(seat he).2.1,pass_le (hu c) ge.le⟩
    obtain ⟨cl,bc⟩ := paidCut hu hw cap ca.1 cb.1 cx.1 e gl Subset.rfl old
    refine ⟨cl,?_⟩
    intro r ne z zl
    by_contra! up
    exact (exclusive hu hw cap e ca.1 cb.1 cx.1 cl ne bc).2 z zl (seat up.le)
  have ac := seat pa
  have bc := seat pb
  have at' : EfxTwin.V (u a) T ≤ EfxTwin.V (u a) A :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans pa
  have bt : EfxTwin.V (u b) T ≤ EfxTwin.V (u b) B :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans pb
  exact finish hw ⟨d.2.1,d.1,d.2.2.symm⟩ e ca cb cx (cleanL hu hw cap e ca.1 cb.1 cx.1)
    paid.1 ⟨ac.2.1,ac.2.2,pass_le (hu a) at',fun _ h => (paid.2 a d.2.1 _ h).trans pa⟩
    ⟨bc.1,bc.2.2,pass_le (hu b) bt,fun _ h => (paid.2 b d.2.2 _ h).trans pb⟩

lemma peakSeats (hu : ∀ i, Pos (u i)) (p : Private u A B T) :
    ∃ a b c, Apart a b c ∧ peaks u A B T a ≤ EfxTwin.V (u a) A ∧
      peaks u A B T b ≤ EfxTwin.V (u b) B ∧ peaks u A B T c ≤ EfxTwin.V (u c) T := by
  obtain ⟨a,b,c,d,⟨x,-,l⟩,⟨y,-,r⟩,hi⟩ := p
  have q := r.le.trans ((sm (hu b)).monotone (erase_subset _ _))
  exact ⟨a,b,c,d,max_le le_rfl (l.le.trans ((sm (hu a)).monotone (erase_subset _ _))),
    max_le ((le_max_left _ _).trans q) (max_le le_rfl ((le_max_right _ _).trans q)),
    max_le (max_lt_iff.mp hi).1.le (max_le (max_lt_iff.mp hi).2.le le_rfl)⟩
end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_exterior_cap {m : ℕ} {u : Rows m} {w : Row m} {R A B T X Y : Bag m} {j : I}
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (reg : Region R A B T)
    (priv : Private u A B T) (xy : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (cheap : ∀ i g, g ∈ X → EfxTwin.V (u i) (X.erase g) ≤ peaks u A B T i)
    (jy : OK (u j) Y X A B T) (high : EfxTwin.V w T < EfxTwin.V w X) :
    ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ := by
  obtain ⟨J,s,cj⟩ := selectClean high
  obtain ⟨a,b,c,d,pa,pb,pc⟩ := peakSeats hu priv
  have sp : Split R J (R \ J) := ⟨disjoint_sdiff_self_right,
    union_sdiff_of_subset (s.trans (subset_union_left.trans sub))⟩
  have e := packRev (packRot (packA (packRot (packRot (reg.cut sp)))))
  have yl : Y ⊆ R \ J := subset_sdiff.mpr ⟨subset_union_right.trans sub,(xy.mono_left s).symm⟩
  have small (i : I) (g) (h : g ∈ J) : EfxTwin.V (u i) (J.erase g) ≤ peaks u A B T i :=
    ((sm (hu i)).monotone (erase_subset_erase g s)).trans (cheap i g (s h))
  exact EfxThreeFree.real (guardHigh hu hw cap ca cb cj e d pa pb pc small
    (j:=j) ⟨pass_shrink (hu j) jy.2.2.2 yl Subset.rfl,pass_shrink (hu j) jy.2.1 yl Subset.rfl,
      pass_shrink (hu j) jy.2.2.1 yl Subset.rfl,pass_shrink (hu j) jy.1 yl s⟩)
