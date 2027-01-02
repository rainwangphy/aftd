import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion

/-!
# efx_twin_two_spares_private

Topic: fair_division   Node: 7d659858259e

Provenance: helper lemma. OP-7, IN-3967. Universal version of efx_twin_private_markets for pairs leaving two unused goods. Reduce the upper threshold to the highest return floor before minimizing.

Use the three positive additive helper rows and the Returns hypotheses of efx_twin_shared_deletions. The goods partition into R,A,B,T. In each row let τ denote the largest value of a deletion, zero on the empty set. Returning T, A or B to R gives respective floors max(τ(A),τ(B)), max(T,τ(B)), max(T,τ(A)). In each row F is the highest of the three floors, L the lowest, M the highest full value of A,B,T. A deletion of A beats B and T in one row, a deletion of B beats A and T in a second row, and T beats A and B in the third. No return allows a complete EFX allocation or a partial EFX witness at its stated floors. A witness requires a holder weakly preferring her own seat to a second seat which pays her floor and covers all deletions of the third. Take i and j on disjoint seats X,Y in R in mutual EFX strictly above F, leaving at least two unused goods in R. Exactly two goods remain unused. The pair minimizes the total number of goods taken among all such pairs for i and j without any limitation on unused goods. Each deletion of either seat leaves at most F for its holder. The two holders each value the opposite seat below F and the third helper values both whole seats below L.
-/

set_option maxHeartbeats 1200000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F M : I → ℝ} {R T X Y A B : Bag m} {i j k : I}

lemma Returns.flat (h : Returns u F M R T) : Returns u F F R T := by
  refine ⟨h.pos,h.dt,h.below,h.miss,fun _ => le_rfl,
    fun i j k P Q d pay => (h.cap k).trans_lt (h.block i j k P Q d pay),
    h.omission,h.nw,h.nc,?_⟩
  intro k
  obtain ⟨S,rs,hi,lo,nw,nc⟩ := h.own k
  exact ⟨S,rs,(h.cap k).trans hi,lo,nw,nc⟩

lemma Returns.spareBound (h : Returns u F M R T) (d : Apart i j k)
    (p : Duo u F R X Y i j) : (R \ (X ∪ Y)).card ≤ 2 := by
  classical
  let seats := fun v : Bag m × Bag m => Duo u F R v.1 v.2 i j
  obtain ⟨⟨P,Q⟩,hp,minimal⟩ := (univ.filter seats).exists_min_image
    (fun v => v.1.card + v.2.card) ⟨(X,Y),mem_filter.mpr ⟨mem_univ _,p⟩⟩
  have s : Shortest u F R P Q i j := ⟨(mem_filter.mp hp).2,fun P Q p =>
    minimal (P,Q) (mem_filter.mpr ⟨mem_univ _,p⟩)⟩
  have h' := h.flat
  have lim := h'.atMostTwo d.1 s.1 (s.flip.cross h' ⟨d.1.symm,d.2.2,d.2.1⟩) (s.cross h' d)
  have small := s.2 X Y p
  rw [card_sdiff_of_subset s.1.sub,card_union_of_disjoint s.1.xy] at lim
  rw [card_sdiff_of_subset p.sub,card_union_of_disjoint p.xy]
  omega

lemma Returns.twoShortest (h : Returns u F M R T) (d : Apart i j k)
    (p : Duo u F R X Y i j) (many : 2 ≤ (R \ (X ∪ Y)).card) :
    Shortest u F R X Y i j := by
  refine ⟨p,?_⟩
  intro P Q w
  have lim := h.spareBound d w
  rw [card_sdiff_of_subset w.sub,card_union_of_disjoint w.xy] at lim
  rw [card_sdiff_of_subset p.sub,card_union_of_disjoint p.xy] at many
  omega

lemma offerLowAtFloors (hu : ∀ i, Pos (u i)) (off : Offer u R A B T k) (d : Apart i j k)
    (p : Duo u (highest u A B T) R X Y i j)
    (kx : EfxTwin.V (u k) X ≤ peaks u A B T k) (ky : EfxTwin.V (u k) Y ≤ peaks u A B T k) :
    EfxTwin.V (u k) X < lowerFee u A B T k ∧ EfxTwin.V (u k) Y < lowerFee u A B T k := by
  obtain ⟨S,G,rs,high,lo,le,floor,closed⟩ := off
  have test {a b : I} {P Q : Bag m} (e : Apart a b k)
      (pair : Duo u (highest u A B T) R P Q a b)
      (capP : EfxTwin.V (u k) P ≤ peaks u A B T k)
      (best : EfxTwin.V (u k) Q ≤ EfxTwin.V (u k) P) :
      EfxTwin.V (u k) P < lowerFee u A B T k := by
    by_contra! win
    have ax := pair.ix.le
    have byy := pair.jy.le
    have cut := disjoint_union_left.mp (rs.mono_left pair.sub)
    have all : S ∪ P ∪ Q ⊆ R ∪ S := by
      rw [union_assoc,union_comm S]
      exact union_subset_union pair.sub Subset.rfl
    exact closed (.inl ⟨k,a,b,S,P,Q,⟨e.2.1.symm,e.2.2.symm,e.1⟩,
      cut.1.symm,cut.2.symm,pair.xy,all,capP.trans high,
      ⟨floor.trans win,pass_le (hu k) best⟩,
      ⟨(le a).trans ax,pair.ip⟩,pass_le (hu a) ((lo a e.2.1).trans ax),
      ⟨(le b).trans byy,pair.jp⟩,pass_le (hu b) ((lo b e.2.2).trans byy)⟩)
  rcases le_total (EfxTwin.V (u k) Y) (EfxTwin.V (u k) X) with l|l
  · have upper := test d p kx l
    exact ⟨upper,l.trans_lt upper⟩
  have upper := test ⟨d.1.symm,d.2.2,d.2.1⟩ p.flip ky l
  exact ⟨l.trans_lt upper,upper⟩


end EfxSpare
open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_two_spares_private {m : ℕ} {u : Rows m} {R T A B X Y : Bag m} {i j k : I}
    (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (d : Apart i j k) (p : Duo u (highest u A B T) R X Y i j)
    (many : 2 ≤ (R \ (X ∪ Y)).card) :
    (R \ (X ∪ Y)).card = 2 ∧ Shortest u (highest u A B T) R X Y i j ∧
    price (u i) ∅ X ≤ highest u A B T i ∧ price (u j) ∅ Y ≤ highest u A B T j ∧
    EfxTwin.V (u i) Y < highest u A B T i ∧ EfxTwin.V (u j) X < highest u A B T j ∧
    EfxTwin.V (u k) X < lowerFee u A B T k ∧ EfxTwin.V (u k) Y < lowerFee u A B T k := by
  have s := h.twoShortest d p many
  have d' : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  obtain ⟨kx,ky⟩ := s.missing h.flat d
  exact ⟨le_antisymm (h.spareBound d p) many,s,s.price h.flat d,s.flip.price h.flat d',
    s.flip.cross h.flat d',s.cross h.flat d,offerLowAtFloors h.pos (offers h.pos reg priv shut k) d p
    (kx.le.trans (h.cap k)) (ky.le.trans (h.cap k))⟩
