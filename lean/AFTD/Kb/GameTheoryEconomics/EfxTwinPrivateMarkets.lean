import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxSharedSeatReturn
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction

/-!
# efx_twin_private_markets

Topic: fair_division   Node: 61c4247b81b1

Provenance: helper lemma. OP-7, IN-3967. Three free bundles from efx_twin_three_reserves and efx_twin_exclusive_reserves. Use efx_twin_shared_deletions and efx_twin_private_pairs to strengthen the private branch of that reduction. The proof does not assume completion from a partial witness (arXiv:2612.45371 Theorem 9(i)).

Three helpers with positive additive valuations having distinct subset sums share the goods with two copies of a positive additive row w. Partition the goods into R,A,B,T, with T nonempty. A,B are above w(T) in w value and every one-good deletion of either is at most w(T). There is a division of R between two helpers who pass the EFX comparisons against all four other bundles. In every such division the missing helper prefers some deletion of an occupied bundle to all of A,B,T. No three bundles worth more than w(T) to w admit such a division of the complement. Write τ for maximal deletion value, zero on empty bundles. Consider the three markets formed by adding one reserve back to R. When returning T, the floors in each row are the larger of τ(A) and τ(B). When returning A or B use the larger of full T and the deletion value of the other high reserve. One of these markets admits a complete EFX allocation at its floors or a partial EFX witness there, or the following all hold. A witness requires a holder who weakly prefers her receipt to a second seat that would pay her floor and cover deletions of the third. In the remaining case the reserves have exclusive supporters as in efx_twin_exclusive_reserves. The three returns satisfy EfxSpare.Returns with F the rowwise maximum of the three floors and M the rowwise maximum of the three full reserves. For any prescribed pair of helpers there are disjoint seats in R, minimizing the total number of goods among their mutual EFX pairs strictly above M. They leave one or two goods of R unused. Any deletion of either seat is worth at most M to its holder. Each holder values the other seat below her F, and the missing helper values both seats in full below the minimum of her three return floors.
-/

set_option maxHeartbeats 1300000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T X Y S A B : Bag m} {i j k : I} {F G : I → ℝ}

/-- Lower of the three return prices in each row. -/
noncomputable def lowerFee (u : Rows m) (A B T : Bag m) (i : I) :=
  min (costs u A B i) (min (fees u B T i) (fees u A T i))

def OpenMarket (u : Rows m) (F : I → ℝ) (D : Bag m) :=
  Witness u F D ∨ Complete u F D

def Opening (u : Rows m) (R A B T : Bag m) :=
  OpenMarket u (costs u A B) (R ∪ T) ∨ OpenMarket u (fees u B T) (R ∪ A) ∨
    OpenMarket u (fees u A T) (R ∪ B)

lemma OpenMarket.lower (h : OpenMarket u F S) (le : ∀ a, G a ≤ F a) : OpenMarket u G S := by
  have go {a : I} {P Q : Bag m} (z : Take u F a P Q) : Take u G a P Q :=
    ⟨(le a).trans z.1,z.2⟩
  rcases h with w|c
  · obtain ⟨a,b,c,P,Q,Z,d,pq,pz,qz,tot,p,x,y,o,t,v⟩ := w
    exact .inl ⟨a,b,c,P,Q,Z,d,pq,pz,qz,tot,p,go x,go y,o,go t,v⟩
  obtain ⟨a,b,c,P,Q,Z,d,pq,pz,qz,tot,x,y,o,p,t,v⟩ := c
  exact .inr ⟨a,b,c,P,Q,Z,d,pq,pz,qz,tot,go x,y,go o,p,go t,v⟩

def Offer (u : Rows m) (R A B T : Bag m) (k : I) :=
  ∃ (S : Bag m) (G : I → ℝ), Disjoint R S ∧ peaks u A B T k ≤ EfxTwin.V (u k) S ∧
    (∀ i, i ≠ k → EfxTwin.V (u i) S ≤ highest u A B T i) ∧
    (∀ i, G i ≤ highest u A B T i) ∧
    G k ≤ lowerFee u A B T k ∧ ¬ OpenMarket u G (R ∪ S)

lemma offers (hu : ∀ i, Pos (u i)) (reg : Region R A B T) (priv : Private u A B T) (no : ¬ Opening u R A B T)
    (k : I) : Offer u R A B T k := by
  obtain ⟨a,b,c,d,⟨x,xa,l⟩,⟨y,yb,r⟩,hi⟩ := priv
  have la : max (EfxTwin.V (u a) B) (EfxTwin.V (u a) T) < highest u A B T a :=
    l.trans_le (((erasePrice xa).trans (le_max_left _ _)).trans (costPay a))
  have lb : max (EfxTwin.V (u b) A) (EfxTwin.V (u b) T) < highest u A B T b :=
    r.trans_le (((erasePrice yb).trans (le_max_right _ _)).trans (costPay b))
  have fi : ∀ i, fees u B T i ≤ highest u A B T i :=
    fun i => priceLe (highPay i) fun _ h => ((erasePrice h).trans (le_max_right _ _)).trans (costPay i)
  have se : ∀ i, fees u A T i ≤ highest u A B T i :=
    fun i => priceLe (highPay i) fun _ h => ((erasePrice h).trans (le_max_left _ _)).trans (costPay i)
  have left : fees u B T a ≤ lowerFee u A B T a := by
    have peak : EfxTwin.V (u a) (A.erase x) ≤ costs u A B a :=
      (erasePrice xa).trans (le_max_left _ _)
    have goal : EfxTwin.V (u a) (A.erase x) ≤ fees u A T a := erasePrice xa
    exact le_min (priceLe ((max_lt_iff.mp l).2.le.trans peak)
      (fun _ h => (erasePrice h).trans (le_max_right _ _)))
      (le_min le_rfl (priceLe lePrice (fun _ _ => ((sm (hu a)).monotone (erase_subset _ _)).trans
        ((max_lt_iff.mp l).1.le.trans goal))))
  have right : fees u A T b ≤ lowerFee u A B T b := by
    have peak : EfxTwin.V (u b) (B.erase y) ≤ costs u A B b :=
      (erasePrice yb).trans (le_max_right _ _)
    have goal : EfxTwin.V (u b) (B.erase y) ≤ fees u B T b := erasePrice yb
    exact le_min (priceLe ((max_lt_iff.mp r).2.le.trans peak)
      (fun _ h => (erasePrice h).trans (le_max_left _ _)))
      (le_min (priceLe lePrice (fun _ _ => ((sm (hu b)).monotone (erase_subset _ _)).trans
        ((max_lt_iff.mp r).1.le.trans goal))) le_rfl)
  have last : costs u A B c ≤ lowerFee u A B T c := by
    have p := (payCosts (hu c) ((sm (hu c)).monotone (empty_subset T))).mpr
      ⟨pass_le (hu c) (max_lt_iff.mp hi).1.le,pass_le (hu c) (max_lt_iff.mp hi).2.le⟩
    exact le_min le_rfl (le_min (p.trans lePrice) (p.trans lePrice))
  rcases EfxThird.all3 d.1 d.2.1 d.2.2 k with ka|kb|kc
  · subst k
    refine ⟨A,fees u B T,reg.rot.last,?_,?_,fi,left,
      fun e => no (.inr (.inl e))⟩
    · exact max_le le_rfl (l.le.trans ((sm (hu a)).monotone (erase_subset _ _)))
    intro t ne
    rcases EfxThird.all3 d.1 d.2.1 d.2.2 t with rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact (max_lt_iff.mp lb).1.le
    exact (max_lt_iff.mp hi).1.le.trans (highPay _)
  · subst k
    refine ⟨B,fees u A T,reg.sw.rot.last,?_,?_,se,right,
      fun e => no (.inr (.inr e))⟩
    · have q := r.le.trans ((sm (hu b)).monotone (erase_subset _ _))
      exact max_le ((le_max_left _ _).trans q) (max_le le_rfl ((le_max_right _ _).trans q))
    intro t ne
    rcases EfxThird.all3 d.1 d.2.1 d.2.2 t with rfl|rfl|rfl
    · exact (max_lt_iff.mp la).1.le
    · exact (ne rfl).elim
    exact (max_lt_iff.mp hi).2.le.trans (highPay _)
  subst k
  exact ⟨T,costs u A B,reg.last,max_le (max_lt_iff.mp hi).1.le
    (max_le (max_lt_iff.mp hi).2.le le_rfl),fun t _ => highPay t,costPay,
    last,fun e => no (.inl e)⟩

lemma assembleReturns (hu : ∀ i, Pos (u i)) (inj : ∀ i, Function.Injective (EfxTwin.V (u i)))
    (reg : Region R A B T) (nt : T.Nonempty) (bl : Block u A B T)
    (om : Omit u (costs u A B) R T) (priv : Private u A B T) (no : ¬ Opening u R A B T) :
    Returns u (highest u A B T) (peaks u A B T) R T := by
  have absent : ¬ OpenMarket u (highest u A B T) (R ∪ T) := fun h => no (.inl (h.lower costPay))
  refine ⟨hu,reg.last,highPay,distinctPrice hu inj reg nt,underPeak hu,?_,?_,
    fun e => absent (.inl e),fun e => absent (.inr e),?_⟩
  · intro i j k P Q d s
    exact obstruct bl d (seated hu reg d.1 costPay highPay s)
  · intro i j X Y g ne dis sub gg x y
    exact om i j X Y g ne dis sub gg ⟨(costPay i).trans x.1,x.2⟩ ⟨(costPay j).trans y.1,y.2⟩
  intro k
  obtain ⟨S,G,rs,high,lo,price,-,closed⟩ := offers hu reg priv no k
  have lost : ¬ OpenMarket u (highest u A B T) (R ∪ S) := fun e => closed (e.lower price)
  exact ⟨S,rs,high,lo,fun e => lost (.inl e),fun e => lost (.inr e)⟩

lemma offerLow (hu : ∀ i, Pos (u i)) (off : Offer u R A B T k) (d : Apart i j k)
    (p : Duo u (peaks u A B T) R X Y i j)
    (kx : EfxTwin.V (u k) X ≤ peaks u A B T k) (ky : EfxTwin.V (u k) Y ≤ peaks u A B T k) :
    EfxTwin.V (u k) X < lowerFee u A B T k ∧ EfxTwin.V (u k) Y < lowerFee u A B T k := by
  obtain ⟨S,G,rs,high,lo,le,floor,closed⟩ := off
  have test {a b : I} {P Q : Bag m} (e : Apart a b k)
      (pair : Duo u (peaks u A B T) R P Q a b)
      (capP : EfxTwin.V (u k) P ≤ peaks u A B T k)
      (best : EfxTwin.V (u k) Q ≤ EfxTwin.V (u k) P) :
      EfxTwin.V (u k) P < lowerFee u A B T k := by
    by_contra! win
    have ax := (underPeak hu a).trans pair.ix.le
    have byy := (underPeak hu b).trans pair.jy.le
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

def AllPrivate (u : Rows m) (R A B T : Bag m) :=
  ∀ i j k, Apart i j k → ∃ X Y, Shortest u (peaks u A B T) R X Y i j ∧
    (R \ (X ∪ Y)).Nonempty ∧ (R \ (X ∪ Y)).card ≤ 2 ∧
    price (u i) ∅ X ≤ peaks u A B T i ∧ price (u j) ∅ Y ≤ peaks u A B T j ∧
    EfxTwin.V (u i) Y < highest u A B T i ∧ EfxTwin.V (u j) X < highest u A B T j ∧
    EfxTwin.V (u k) X < lowerFee u A B T k ∧ EfxTwin.V (u k) Y < lowerFee u A B T k

end EfxSpare

open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_private_markets {m : ℕ} (u : Rows m) (w : Row m) (R A B T : Bag m)
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (inj : ∀ i, Function.Injective (EfxTwin.V (u i)))
    (nt : T.Nonempty) (reg : Region R A B T) (bl : Block u A B T)
    (free : Free u A B T) (ca : Clean w T A) (cb : Clean w T B) (cap : Cap u w (EfxTwin.V w T)) :
    Opening u R A B T ∨ (Private u A B T ∧
      Returns u (highest u A B T) (peaks u A B T) R T ∧ AllPrivate u R A B T) := by
  by_cases no : Opening u R A B T
  · exact .inl no
  right
  have priv : Private u A B T := by
    rcases efx_twin_exclusive_reserves u w _ A B T hu hw reg bl free ca cb cap with a|b|c|d
    · exact (no (.inl (.inl a))).elim
    · exact (no (.inr (.inl (.inl b)))).elim
    · exact (no (.inr (.inr (.inl c)))).elim
    exact d.1
  have h := assembleReturns hu inj reg nt bl (noExtend hu hw reg ca cb cap) priv no
  refine ⟨priv,h,?_⟩
  intro i j k d
  obtain ⟨X,Y,s,sp,sz,x,y,iy,jx,kx,ky⟩ :=
    efx_twin_private_pairs h d (stSupport reg (prescribe hu bl free i j d.1))
  exact ⟨X,Y,s,sp,sz,x,y,iy,jx,offerLow hu (offers hu reg priv no k) d s.1
    (kx.le.trans (h.cap k)) (ky.le.trans (h.cap k))⟩
