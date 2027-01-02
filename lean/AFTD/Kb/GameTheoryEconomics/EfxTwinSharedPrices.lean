import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinTwoSparesPrivate
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair

/-!
# efx_twin_shared_prices

Topic: fair_division   Node: 257148b071d2

Provenance: helper lemma. OP-7, IN-3967. Apply efx_twin_two_spares_private to each of the two choices in efx_twin_shared_deletions. Quantifies the gap between M and L.

Use the three positive additive helper rows and the Returns hypotheses of efx_twin_shared_deletions. The goods partition into R,A,B,T. In each row let τ denote the largest value of a deletion, zero on the empty set. Returning T, A or B to R gives respective floors max(τ(A),τ(B)), max(T,τ(B)), max(T,τ(A)). In each row F is the highest of the three floors, L the lowest, M the highest full value of A,B,T. A deletion of A beats B and T in one row, a deletion of B beats A and T in a second row, and T beats A and B in the third. No return allows a complete EFX allocation or a partial EFX witness at its stated floors. A witness requires a holder weakly preferring her own seat to a second seat which pays her floor and covers all deletions of the third. Suppose X,Y are disjoint subsets of R leaving some good unused and that i or k may hold X with j holding Y in mutual EFX at F. Then exactly one good remains unused. For distinct goods x,y of X, the following hold for (i,k,x) and with the roles changed to (k,i,y). The pair i on X minus x and j on Y is shortest among their mutual EFX pairs strictly above F on R. The first seat pays i strictly above M. Each deletion of either seat leaves at most F for its holder. The missing helper k values both whole seats below L. Helper j values X minus x below F.
-/

set_option maxHeartbeats 1400000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {R T X Y A B : Bag m} {i j k : I} {x : Fin m}

def TrimReceipt (u : Rows m) (R A B T X Y : Bag m) (i j k : I) (x : Fin m) :=
  x ∈ X ∧ peaks u A B T i < EfxTwin.V (u i) (X.erase x) ∧
  EfxTwin.V (u k) (X.erase x) < lowerFee u A B T k ∧
  EfxTwin.V (u k) Y < lowerFee u A B T k ∧
  EfxTwin.V (u j) (X.erase x) < highest u A B T j ∧
  price (u i) ∅ (X.erase x) ≤ highest u A B T i ∧
  price (u j) ∅ Y ≤ highest u A B T j ∧
  Shortest u (highest u A B T) R (X.erase x) Y i j

lemma obtainReceipt (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (s : Shared u (highest u A B T) R X Y i k j) :
    (R \ (X ∪ Y)).card = 1 ∧ ∃ t, TrimReceipt u R A B T X Y i j k t := by
  have d : Apart i j k := ⟨s.apart.2.1,s.apart.1,s.apart.2.2.symm⟩
  have high := h.above s
  obtain ⟨g,gg⟩ := s.spare
  have cheap : EfxTwin.V (u i) Y < rate u (highest u A B T) i X := by
    by_contra! win
    exact EfxOneSpare.oneSpare h.pos h.dt h.nw h.omission d s.xy s.sub gg s.left s.lone
      (.inl s.right) (.inr s.right) (.inl ((canPay h.pos).mpr win))
  rw [rate,max_eq_right ((h.cap i).trans high.le)] at cheap
  obtain ⟨t,tx,win⟩ := lt_price
    ((((sm (h.pos i)).monotone (empty_subset T)).trans (h.below i)).trans
      ((h.cap i).trans (le_max_left _ _))) (max_lt_iff.mpr ⟨high,cheap⟩)
  have a := (max_lt_iff.mp win).1
  have pair : Duo u (highest u A B T) R (X.erase t) Y i j :=
    ⟨s.xy.mono_left (erase_subset _ _),(union_subset_union (erase_subset _ _) Subset.rfl).trans s.sub,
      (h.cap i).trans_lt a,s.lone.1.lt_of_ne (h.miss j Y (subset_union_right.trans s.sub)).symm,
      pass_le (h.pos i) (max_lt_iff.mp win).2.le,
      pass_shrink (h.pos j) s.lone.2 Subset.rfl (erase_subset _ _)⟩
  have size : (R \ (X.erase t ∪ Y)).card = (R \ (X ∪ Y)).card + 1 := by
    have sm := card_le_card s.sub
    rw [card_union_of_disjoint s.xy] at sm
    rw [card_sdiff_of_subset pair.sub,card_union_of_disjoint pair.xy,card_erase_of_mem tx,
      card_sdiff_of_subset s.sub,card_union_of_disjoint s.xy]
    have pos := card_pos.mpr (show X.Nonempty from ⟨_,tx⟩)
    omega
  have pos := card_pos.mpr s.spare
  obtain ⟨eq,small,px,py,-,low,poor,low'⟩ :=
    efx_twin_two_spares_private h reg priv shut d pair (by omega)
  exact ⟨by omega,t,tx,a,poor,low',low,px,py,small⟩

end EfxSpare
open EfxSpare Finset EfxTwin EfxThreeFree

theorem efx_twin_shared_prices {m : ℕ} {u : Rows m} {R T A B X Y : Bag m} {i j k : I}
    (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (s : Shared u (highest u A B T) R X Y i k j) :
    (R \ (X ∪ Y)).card = 1 ∧ ∃ x y, x ≠ y ∧
      TrimReceipt u R A B T X Y i j k x ∧ TrimReceipt u R A B T X Y k j i y := by
  obtain ⟨one,x,hx⟩ := obtainReceipt h reg priv shut s
  obtain ⟨-,y,hy⟩ := obtainReceipt h reg priv shut s.flip
  refine ⟨one,x,y,?_,hx,hy⟩
  intro e
  subst y
  exact (hy.2.1.trans hx.2.2.1).not_ge ((min_le_left _ _).trans (cost_peak (h.pos k)))
