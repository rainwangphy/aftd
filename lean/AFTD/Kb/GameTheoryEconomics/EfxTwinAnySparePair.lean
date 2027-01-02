import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedPrices
import AFTD.Kb.GameTheoryEconomics.EfxTwinTwoSparesPrivate
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists

/-!
# efx_twin_any_spare_pair

Topic: fair_division   Node: 4eb9f72604bd

Provenance: helper lemma. OP-7, IN-3967. Extend efx_twin_two_spares_private and efx_twin_shared_prices to an arbitrary pair with a spare, without a shortest choice.

Use the three positive additive helper rows and the Returns hypotheses of efx_twin_shared_deletions. The goods partition into R,A,B,T. In each row let τ denote the largest value of a deletion, zero on the empty set. Returning T, A or B to R gives respective floors max(τ(A),τ(B)), max(T,τ(B)), max(T,τ(A)). In each row F is the highest of the three floors, L the lowest, M the highest full value of A,B,T. A deletion of A beats B and T in one row, a deletion of B beats A and T in a second row, and T beats A and B in the third. No return allows a complete EFX allocation or a partial EFX witness at its stated floors. A witness requires a holder weakly preferring her own seat to a second seat which pays her floor and covers all deletions of the third. Take any two disjoint parts X,Y of R in mutual EFX for i,j strictly above F with at least one good unused in R. At least one holder loses affordability on every deletion of her seat. The opposite holder values that seat below F and the missing helper values it below L. For either seat with every deletion at most M in its holder’s row the same two strict bounds hold for the other rows. Whenever the holder of either seat can delete a good and remain strictly above F, doing so gives a shortest mutual EFX pair strictly above F for those same two holders.
-/

set_option maxHeartbeats 1700000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {R T X Y A B : Bag m} {i j k : I} {x : Fin m}

lemma peelPrice (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (d : Apart i j k) (p : Duo u (highest u A B T) R X Y i j)
    (sp : (R \ (X ∪ Y)).Nonempty) (sl : price (u i) ∅ X ≤ peaks u A B T i) :
    EfxTwin.V (u j) X < highest u A B T j ∧ EfxTwin.V (u k) X < lowerFee u A B T k := by
  have ix := p.first h.flat
  have jy := p.flip.first h.flat
  have cannot : ¬ Take u (highest u A B T) k X Y := by
    intro hold
    have s : Shared u (highest u A B T) R X Y i k j :=
      ⟨⟨d.2.1,d.1,d.2.2.symm⟩,p.xy,p.sub,sp,ix,hold,jy⟩
    exact (h.above s).not_ge sl
  by_cases claim : Take u (highest u A B T) k Y X
  · have s : Shared u (highest u A B T) R Y X j k i :=
      ⟨⟨d.2.2,d.1.symm,d.2.1.symm⟩,p.xy.symm,p.flip.sub,by rw [union_comm];exact sp,jy,claim,ix⟩
    obtain ⟨-,a,b,-,left,right⟩ := efx_twin_shared_prices h reg priv shut s
    have cheap := right.2.2.2.1
    exact ⟨cheap.trans_le ((min_le_left _ _).trans (costPay j)),left.2.2.2.1⟩
  have low : max (EfxTwin.V (u k) X) (EfxTwin.V (u k) Y) < highest u A B T k := by
    by_contra! paid
    rcases le_total (EfxTwin.V (u k) Y) (EfxTwin.V (u k) X) with f|f
    · rw [max_eq_left f] at paid
      exact cannot ⟨paid,pass_le (h.pos k) f⟩
    rw [max_eq_right f] at paid
    exact claim ⟨paid,pass_le (h.pos k) f⟩
  obtain ⟨kx,ky⟩ := max_lt_iff.mp low
  refine ⟨?_,(offerLowAtFloors h.pos (offers h.pos reg priv shut k) d p
      (kx.le.trans (h.cap k)) (ky.le.trans (h.cap k))).1⟩
  by_contra! pay
  obtain ⟨Z,sh⟩ := h.makeShared d p.xy p.sub ix jy pay kx.le
  exact (h.above sh).not_ge sl

lemma peelMove (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (d : Apart i j k) (p : Duo u (highest u A B T) R X Y i j)
    (sp : (R \ (X ∪ Y)).Nonempty) (hx : x ∈ X)
    (pay : highest u A B T i < EfxTwin.V (u i) (X.erase x))
    (ok : Pass (u i) (X.erase x) Y) :
    price (u j) ∅ Y ≤ highest u A B T j ∧
    Shortest u (highest u A B T) R (X.erase x) Y i j := by
  have w : Duo u (highest u A B T) R (X.erase x) Y i j :=
    ⟨p.xy.mono_left (erase_subset _ _),(union_subset_union (erase_subset _ _) Subset.rfl).trans p.sub,
    pay,p.jy,ok,pass_shrink (h.pos j) p.jp Subset.rfl (erase_subset _ _)⟩
  have many : 2 ≤ (R \ (X.erase x ∪ Y)).card := by
    have pos := card_pos.mpr sp
    rw [card_sdiff_of_subset p.sub,card_union_of_disjoint p.xy] at pos
    rw [card_sdiff_of_subset w.sub,card_union_of_disjoint w.xy,card_erase_of_mem hx]
    have n := card_pos.mpr (show X.Nonempty from ⟨_,hx⟩)
    omega
  obtain ⟨-,s,-,y,-⟩ := efx_twin_two_spares_private h reg priv shut d w many
  exact ⟨y,s⟩

lemma noCyclePair (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (d : Apart i j k) (p : Duo u (highest u A B T) R X Y i j)
    (sp : (R \ (X ∪ Y)).Nonempty) :
    EfxTwin.V (u i) Y ≤ EfxTwin.V (u i) X ∨ EfxTwin.V (u j) X ≤ EfxTwin.V (u j) Y := by
  by_contra! dark
  have ix := p.first h.flat
  have jy := p.flip.first h.flat
  have iy : Take u (highest u A B T) i Y X := ⟨ix.1.trans dark.1.le,pass_le (h.pos i) dark.1.le⟩
  have jx : Take u (highest u A B T) j X Y := ⟨jy.1.trans dark.2.le,pass_le (h.pos j) dark.2.le⟩
  obtain ⟨g,gg⟩ := sp
  have denied := EfxOneSpare.oneSpare h.pos h.dt h.nw h.omission d p.xy p.sub gg ix jy
  have low : max (EfxTwin.V (u k) X) (EfxTwin.V (u k) Y) < highest u A B T k := by
    by_contra! paid
    rcases le_total (EfxTwin.V (u k) Y) (EfxTwin.V (u k) X) with f|f
    · rw [max_eq_left f] at paid
      exact denied (.inl ⟨paid,pass_le (h.pos k) f⟩) (.inl jx) (.inl iy)
    rw [max_eq_right f] at paid
    exact denied (.inr ⟨paid,pass_le (h.pos k) f⟩) (.inl jx) (.inl iy)
  obtain ⟨x,y⟩ := max_lt_iff.mp low
  exact (h.noTarget d p.xy.symm p.flip.sub iy jx.1 dark.2.le
    ((h.priceBound _ _).trans (y.le.trans (h.cap k)))
    ((h.priceBound _ _).trans (x.le.trans (h.cap k)))).not_ge jy.1


lemma peelDichotomy (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (d : Apart i j k) (p : Duo u (highest u A B T) R X Y i j)
    (sp : (R \ (X ∪ Y)).Nonempty)
    (ge : EfxTwin.V (u i) Y ≤ EfxTwin.V (u i) X) :
    price (u i) ∅ X ≤ highest u A B T i ∨ price (u j) ∅ Y ≤ highest u A B T j := by
  have ix := p.first h.flat
  have jy := p.flip.first h.flat
  by_cases left : Take u (highest u A B T) k X Y
  · have s : Shared u (highest u A B T) R X Y i k j :=
      ⟨⟨d.2.1,d.1,d.2.2.symm⟩,p.xy,p.sub,sp,ix,left,jy⟩
    obtain ⟨-,_,t⟩ := obtainReceipt h reg priv shut s
    exact .inr t.2.2.2.2.2.2.1
  by_cases right : Take u (highest u A B T) k Y X
  · have s : Shared u (highest u A B T) R Y X j k i :=
      ⟨⟨d.2.2,d.1.symm,d.2.1.symm⟩,p.xy.symm,p.flip.sub,by rw [union_comm];exact sp,jy,right,ix⟩
    obtain ⟨-,_,t⟩ := obtainReceipt h reg priv shut s
    exact .inl t.2.2.2.2.2.2.1
  have low : max (EfxTwin.V (u k) X) (EfxTwin.V (u k) Y) < highest u A B T k := by
    by_contra! paid
    rcases le_total (EfxTwin.V (u k) Y) (EfxTwin.V (u k) X) with f|f
    · rw [max_eq_left f] at paid
      exact left ⟨paid,pass_le (h.pos k) f⟩
    rw [max_eq_right f] at paid
    exact right ⟨paid,pass_le (h.pos k) f⟩
  obtain ⟨x,y⟩ := max_lt_iff.mp low
  have poor := h.noTarget (show Apart j i k from ⟨d.1.symm,d.2.2,d.2.1⟩) p.xy.symm p.flip.sub jy ix.1 ge
    ((h.priceBound _ _).trans (y.le.trans (h.cap k)))
    ((h.priceBound _ _).trans (x.le.trans (h.cap k)))
  by_cases high : highest u A B T i < price (u i) ∅ X
  · obtain ⟨g,hg,win⟩ := lt_price
      (((sm (h.pos i)).monotone (empty_subset T)).trans (h.below i)) high
    exact .inr (peelMove h reg priv shut d p sp hg win
      (pass_le (h.pos i) (poor.le.trans win.le))).1
  exact .inl (le_of_not_gt high)

def Firm (u : Rows m) (A B T X : Bag m) (i j k : I) :=
  price (u i) ∅ X ≤ highest u A B T i ∧
  EfxTwin.V (u j) X < highest u A B T j ∧ EfxTwin.V (u k) X < lowerFee u A B T k

lemma peelClass (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (d : Apart i j k) (p : Duo u (highest u A B T) R X Y i j)
    (sp : (R \ (X ∪ Y)).Nonempty)
    (one : price (u i) ∅ X ≤ highest u A B T i ∨ price (u j) ∅ Y ≤ highest u A B T j) :
    (price (u i) ∅ X ≤ peaks u A B T i →
      EfxTwin.V (u j) X < highest u A B T j ∧ EfxTwin.V (u k) X < lowerFee u A B T k) ∧
    ∀ x ∈ X, highest u A B T i < EfxTwin.V (u i) (X.erase x) →
      Shortest u (highest u A B T) R (X.erase x) Y i j := by
  refine ⟨peelPrice h reg priv shut d p sp,?_⟩
  intro x hx pay
  have y := one.resolve_left (pay.trans_le (erasePrice hx)).not_ge
  have d' : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  have l := (peelPrice h reg priv shut d' p.flip (by rw [union_comm];exact sp) (y.trans (h.cap j))).1
  exact (peelMove h reg priv shut d p sp hx pay (pass_le (h.pos i) (l.le.trans pay.le))).2

end EfxSpare
open EfxSpare EfxThreeFree EfxTwin Finset

theorem efx_twin_any_spare_pair {m : ℕ} {u : Rows m} {R T A B X Y : Bag m} {i j k : I}
    (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (d : Apart i j k) (p : Duo u (highest u A B T) R X Y i j)
    (sp : (R \ (X ∪ Y)).Nonempty) :
    (Firm u A B T X i j k ∨ Firm u A B T Y j i k) ∧
    ((price (u i) ∅ X ≤ peaks u A B T i →
      EfxTwin.V (u j) X < highest u A B T j ∧ EfxTwin.V (u k) X < lowerFee u A B T k) ∧
    ∀ x ∈ X, highest u A B T i < EfxTwin.V (u i) (X.erase x) →
      Shortest u (highest u A B T) R (X.erase x) Y i j) ∧
    ((price (u j) ∅ Y ≤ peaks u A B T j →
      EfxTwin.V (u i) Y < highest u A B T i ∧ EfxTwin.V (u k) Y < lowerFee u A B T k) ∧
    ∀ y ∈ Y, highest u A B T j < EfxTwin.V (u j) (Y.erase y) →
      Shortest u (highest u A B T) R (Y.erase y) X j i) := by
  have d' : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  have sp' : (R \ (Y ∪ X)).Nonempty := by rw [union_comm];exact sp
  have one : price (u i) ∅ X ≤ highest u A B T i ∨ price (u j) ∅ Y ≤ highest u A B T j := by
    rcases noCyclePair h d p sp with l|l
    · exact peelDichotomy h reg priv shut d p sp l
    exact (peelDichotomy h reg priv shut d' p.flip sp' l).symm
  have l := peelClass h reg priv shut d p sp one
  have r := peelClass h reg priv shut d' p.flip sp' one.symm
  exact ⟨one.imp (fun t => ⟨t,l.1 (t.trans (h.cap i))⟩) (fun t => ⟨t,r.1 (t.trans (h.cap j))⟩),l,r⟩
