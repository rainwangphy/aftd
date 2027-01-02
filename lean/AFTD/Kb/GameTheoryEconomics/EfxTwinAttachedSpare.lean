import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinHighSeatWithSpare
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeHighSets
import AFTD.Kb.GameTheoryEconomics.EfxTwinHighSeat
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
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
# efx_twin_attached_spare

Topic: fair_division   Node: c288c7b0434f

Provenance: helper lemma. OP-7, IN-3967. Exchange on attaching the only spare to one seat. Keep the shortest choice at the peak prices in efx_twin_private_markets. The common-row conclusion uses efx_twin_high_seat_with_spare.

Use the three positive additive helper rows and the Returns hypotheses of efx_twin_shared_deletions. The goods partition into R,A,B,T. In each row let τ denote the largest value of a deletion, zero on the empty set. Returning T, A or B to R gives respective floors max(τ(A),τ(B)), max(T,τ(B)), max(T,τ(A)). In each row F is the highest of the three floors, L the lowest, M the highest full value of A,B,T. A deletion of A beats B and T in one row, a deletion of B beats A and T in a second row, and T beats A and B in the third. No return allows a complete EFX allocation or a partial EFX witness at its stated floors. A witness requires a holder weakly preferring her own seat to a second seat which pays her floor and covers all deletions of the third. Suppose i on X and j on Y form a shortest pair of disjoint seats in R in mutual EFX strictly above M. There is one spare g, and j still passes all deletions of D=X+g. For every proper subset Z of D, if i values Z at least at F then j values it below F and the third helper k values it below L. The same holds with i and k exchanged. There is x in X for which D minus x is worth more than M for k and less than L for i. Thus i prefers x to g by more than her difference M−L, and k prefers g to x by more than her own difference M−L. Furthermore for any positive w for which A,B are above w(T) with all deletions at most w(T), no free triple is entirely above w(T), and complete five-agent EFX with two copies of w fails, all proper subsets of D have w value at most w(T). A triple is free if two of the helpers divide its complement in mutual EFX covering its deletions.
-/

set_option maxHeartbeats 1600000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T X Y A B D Z : Bag m} {i j k : I}

lemma Shortest.smallRival (s : Shortest u (peaks u A B T) R X Y i j)
    (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (d : Apart i j k) (size : Z.card ≤ X.card)
    (sh : Shared u (highest u A B T) R Z Y i k j) : False := by
  have low := s.flip.cross h (show Apart j i k from ⟨d.1.symm,d.2.2,d.2.1⟩)
  obtain ⟨g,hg,win⟩ := lt_price
    ((((sm (h.pos i)).monotone (empty_subset T)).trans (h.below i)).trans (h.cap i)) (h.above sh)
  have small := s.2 (Z.erase g) Y
    ⟨sh.xy.mono_left (erase_subset _ _),
    (union_subset_union (erase_subset _ _) Subset.rfl).trans sh.sub,win,s.1.jy,
    pass_le (h.pos i) (low.le.trans ((h.cap i).trans win.le)),
    pass_shrink (h.pos j) sh.lone.2 Subset.rfl (erase_subset _ _)⟩
  have lt := card_erase_lt_of_mem hg
  omega

lemma zPrivate (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (d : Apart i j k)
    (zy : Disjoint Z Y) (sub : Z ∪ Y ⊆ R) (sp : (R \ (Z ∪ Y)).Nonempty)
    (iy : EfxTwin.V (u i) Y < highest u A B T i) (ky : EfxTwin.V (u k) Y < highest u A B T k)
    (jy : peaks u A B T j < EfxTwin.V (u j) Y) (jx : EfxTwin.V (u j) Z ≤ EfxTwin.V (u j) Y)
    (deny : ¬Shared u (highest u A B T) R Z Y i k j)
    (iz : highest u A B T i ≤ EfxTwin.V (u i) Z) :
    EfxTwin.V (u j) Z < highest u A B T j ∧ EfxTwin.V (u k) Z < lowerFee u A B T k := by
  have p : Duo u (highest u A B T) R Z Y i j :=
    ⟨zy,sub,iz.lt_of_ne (h.miss i Z (subset_union_left.trans sub)).symm,(h.cap j).trans_lt jy,
      pass_le (h.pos i) (iy.le.trans iz),pass_le (h.pos j) jx⟩
  have kz : EfxTwin.V (u k) Z < highest u A B T k := by
    by_contra! pay
    exact deny ⟨⟨d.2.1,d.1,d.2.2.symm⟩,zy,sub,sp,p.first h.flat,
      ⟨pay,pass_le (h.pos k) (ky.le.trans pay)⟩,p.flip.first h.flat⟩
  have kx := kz.le.trans (h.cap k)
  have ly := ky.le.trans (h.cap k)
  exact ⟨h.noTarget d zy sub (p.first h.flat) p.jy.le jx
    ((h.priceBound _ _).trans kx) ((h.priceBound _ _).trans ly),
    (offerLowAtFloors h.pos (offers h.pos reg priv shut k) d p kx ly).1⟩

def ExclusiveSide (u : Rows m) (A B T Z : Bag m) (i j k : I) :=
  highest u A B T i ≤ EfxTwin.V (u i) Z →
    EfxTwin.V (u j) Z < highest u A B T j ∧ EfxTwin.V (u k) Z < lowerFee u A B T k

lemma smallSide (s : Shortest u (peaks u A B T) R X Y i j)
    (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (d : Apart i j k) (size : D.card ≤ X.card + 1)
    (part : Split R D Y) (ok : Pass (u j) Y D) (z : Z ⊂ D) :
    ExclusiveSide u A B T Z i j k ∧ ExclusiveSide u A B T Z k j i ∧
    ∀ w : Row m, Pos w → Cap u w (EfxTwin.V w T) → Clean w T A → Clean w T B →
      (¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ) → EfxTwin.V w Z ≤ EfxTwin.V w T := by
  have lt := card_lt_card z
  obtain ⟨g,hg,ng⟩ := exists_of_ssubset z
  have zy := part.1.mono_left z.1
  have sub := (union_subset_union z.1 (Subset.refl Y)).trans part.2.subset
  have gg : g ∈ R \ (Z ∪ Y) :=
    mem_sdiff.mpr ⟨part.2.subset (mem_union_left _ hg),fun t =>
      (mem_union.mp t).elim ng (disjoint_left.mp part.1 hg)⟩
  have cover : EfxTwin.V (u j) Z ≤ EfxTwin.V (u j) Y :=
    ((sm (h.pos j)).monotone (show Z ⊆ D.erase g from fun _ hx =>
      mem_erase.mpr ⟨fun e => ng (e ▸ hx),z.1 hx⟩)).trans (ok _ hg)
  have deny : ¬ Shared u (highest u A B T) R Z Y i k j := s.smallRival h d (by omega)
  have iy := s.flip.cross h (show Apart j i k from ⟨d.1.symm,d.2.2,d.2.1⟩)
  have ky := (s.missing h d).2
  have dk : Apart k j i := ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩
  refine ⟨zPrivate h reg priv shut d zy sub ⟨_,gg⟩ iy ky s.1.jy cover deny,
    zPrivate h reg priv shut dk zy sub ⟨_,gg⟩ ky iy s.1.jy cover (fun t => deny t.flip),?_⟩
  intro w hw cap ca cb no
  by_contra! high
  have pay : Take u (highest u A B T) j Y Z :=
    ⟨(h.cap j).trans s.1.jy.le,pass_le (h.pos j) cover⟩
  exact deny (efx_twin_high_seat_with_spare h hw cap ca cb reg priv no shut d high pay sub zy gg).2.2.1
end EfxSpare
open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_attached_spare {m : ℕ} {u : Rows m} {R T A B X Y D : Bag m} {i j k : I} {g : Fin m}
    (h : Returns u (highest u A B T) (peaks u A B T) R T)
    (reg : Region R A B T) (priv : Private u A B T) (shut : ¬ Opening u R A B T)
    (d : Apart i j k) (s : Shortest u (peaks u A B T) R X Y i j)
    (ng : g ∉ X) (add : D = insert g X) (part : Split R D Y) (ok : Pass (u j) Y D) :
    (∀ Z, Z ⊂ D → ExclusiveSide u A B T Z i j k ∧ ExclusiveSide u A B T Z k j i ∧
      ∀ w : Row m, Pos w → Cap u w (EfxTwin.V w T) → Clean w T A → Clean w T B →
        (¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ) → EfxTwin.V w Z ≤ EfxTwin.V w T) ∧
    ∃ x ∈ X, peaks u A B T k < EfxTwin.V (u k) (D.erase x) ∧
      EfxTwin.V (u i) (D.erase x) < lowerFee u A B T i ∧
      u i g + (peaks u A B T i - lowerFee u A B T i) < u i x ∧
      u k x + (peaks u A B T k - lowerFee u A B T k) < u k g := by
  have n : D.card ≤ X.card + 1 := by rw [add,card_insert_of_notMem ng]
  have test := fun (Z : Bag m) (z : Z ⊂ D) => smallSide s h reg priv shut d n part ok z
  have xs : X ⊂ D := by rw [add]; exact ssubset_insert ng
  have kx := ((test X xs).1 ((h.cap i).trans s.1.ix.le)).2
  have ky := (s.missing h d).2
  have p : Duo u (peaks u A B T) R D Y i j :=
    ⟨part.1,part.2.subset,s.1.ix.trans_le ((sm (h.pos i)).monotone xs.1),s.1.jy,
      pass_shrink (h.pos i) s.1.ip xs.1 Subset.rfl,ok⟩
  have charge : ClaimSeat u (peaks u A B T) D Y k := by
    rcases h.charge d p part.2 with c|c
    · exact c
    exact (c.1.not_ge (ky.le.trans (h.cap k))).elim
  obtain ⟨x,hx,win,-⟩ := charge.2.2
  have lose := ((test _ (erase_ssubset hx)).2.1 ((h.cap k).trans win.le)).2
  have ex : x ≠ g := by
    intro e
    subst x
    rw [add,erase_insert ng] at lose
    exact s.1.ix.not_ge (lose.le.trans ((min_le_left _ _).trans (cost_peak (h.pos i))))
  have eq (f : Row m) : EfxTwin.V f (D.erase x) + f x = f g + EfxTwin.V f X := by
    unfold EfxTwin.V additive_valuation
    rw [sum_erase_add _ _ hx,add,sum_insert ng]
  have ix := s.1.ix
  rw [add,mem_insert] at hx
  exact ⟨test,x,hx.resolve_left ex,win,lose,by linarith only [eq (u i),ix,lose],
    by linarith only [eq (u k),kx,win]⟩
