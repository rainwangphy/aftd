import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinHighSeat
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinSplitReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction

/-!
# efx_twin_free_pair_classification

Topic: fair_division   Node: 004f8da42d71

Provenance: helper lemma. OP-7, IN-3967. Remove the pair minimum in efx_twin_exclusive_reserves by retaining the two strict preferences that drive the direct descent of efx_twin_three_reserves. Use the cutter from efx_twin_high_seat.

Consider three positive additive helper rows and two copies of a positive additive row w. Call three disjoint sets free if two helpers can divide their complement in mutual EFX, each covering all deletions of the three sets. No free triple is entirely above w(T) for w. A high set is worth more than T to w, and is clean if every deletion falls to at most w(T). There is no complete five-agent EFX allocation. Let A,B be clean high sets free with T and R the remaining goods. Assume none of the following three markets admits a complete EFX assignment or witness at its floors. Return T to R with floors max(τ(A),τ(B)), A with max(T,τ(B)), B with max(T,τ(A)), where τ gives the largest one-good deletion value in the row, zero on empty bundles. A witness is a partial EFX assignment meeting all floors with some holder weakly preferring her own seat to a second which pays her floor and covers all deletions of the third. Blocking means that in every seating realizing freedom the missing helper values a deletion of an occupied seat above the three full reserves. Say a helper supports a high reserve if she prefers a deletion of it to both other full reserves. Then either blocking holds and two helpers support different high reserves with the third preferring T to both high reserves, or blocking fails and two helpers support the same high reserve. In the second case the third covers both high reserves on deletion from T. There is a seating with this third helper and one of the two supporters. The missing supporter could join at the common favorite reserve. The third helper receives less than T and the seated supporter has a high deletion in the twins’ row.
-/

set_option maxHeartbeats 1500000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T A B J P Q L : Bag m} {a b c : I}

/-- In the direct case a high deletion of an occupied seat creates two
helpers with the same strict reserve preference. -/
lemma strictDirect (hu : ∀ i, Pos (u i)) (hw : Pos w)
    (cap : Cap u w (EfxTwin.V w T)) (no : ¬ Solved u w)
    (d : Apart a b c) (e : Pack L T A B J)
    (ca : Clean w T A) (cb : Clean w T B) (cj : Clean w T J)
    (jl : OK (u b) L T A B J) (bc : ∃ X Y, Split (L ∪ T) X Y ∧
      Covers (u b) X A B J ∧ Covers (u b) Y A B J)
    (hc : OK (u c) A B J T L) :
    Sole (u a) A B T ∧ OK (u a) A B J T L := by
  obtain ⟨pa,ha⟩ := drop hw hu cap no d e ca cb cj jl bc hc
  refine ⟨?_,ha⟩
  obtain ⟨t,l⟩ := exclusive hu hw cap e ca.1 cb.1 cj.1 jl d.1 bc
  unfold Sole
  by_contra! low
  have h := priceLe (T:=T) (le_max_right (EfxTwin.V (u a) B) _) low
  have bt : EfxTwin.V (u a) T ≤ EfxTwin.V (u a) B := by
    by_contra! lt
    rw [max_eq_right lt.le] at h
    exact pa.not_ge (h.trans lePrice)
  rw [max_eq_left bt] at h
  have cover : Covers (u a) B A B J :=
    ⟨fun _ hg => (erasePrice hg).trans h,pass_le (hu a) le_rfl,
      fun _ hg => (erasePrice hg).trans (pa.le.trans h)⟩
  have hl := cleanL hu hw cap e ca.1 cb.1 cj.1
  exact no (finish hw ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩ e ca cb cj hl jl hc
    ⟨cover.1,cover.2.2,pass_le (hu a) bt,(adv (hu a) t l B cover).2⟩)

def Aligned (u : Rows m) (w : Row m) (A B T : Bag m) : Prop :=
  ∃ a b c, Apart a b c ∧ Sole (u a) A B T ∧ Sole (u c) A B T ∧
    Seat (u b) T A B ∧ ∃ P Q, Two u a b P Q A B T ∧ OK (u c) A B T P Q ∧
      EfxTwin.V (u b) Q < EfxTwin.V (u b) T ∧ ¬ Pass w T P

lemma directObjection (hu : ∀ i, Pos (u i)) (hw : Pos w)
    (cap : Cap u w (EfxTwin.V w T)) (no : ¬ Solved u w)
    (ca : Clean w T A) (cb : Clean w T B) (reg : Region R A B T)
    (nc : ¬ Complete u (fees u B T) (R ∪ A))
    (d : Apart a b c) (two : Two u a b P Q A B T)
    (hc : OK (u c) A B T P Q) (ct : EfxTwin.V (u c) T ≤ EfxTwin.V (u c) A)
    (bad : ¬ Pass w T P) : Aligned u w A B T := by
  have pe := two.2.1
  have ob := two.2.2.2
  have pq := reg.eq pe
  have fail := bad
  unfold Pass at fail
  push Not at fail
  obtain ⟨g,gp,up⟩ := fail
  obtain ⟨J,s,cj⟩ := selectClean up
  have jp := s.trans (erase_subset _ _)
  have sub : J ∪ Q ⊆ R := (union_subset_union jp Subset.rfl).trans pq.subset
  have gg : g ∈ R \ (J ∪ Q) := mem_sdiff.mpr
    ⟨pq ▸ mem_union_left Q gp,fun h => (mem_union.mp h).elim
      (fun f => (mem_erase.mp (s f)).1 rfl) (disjoint_left.mp pe.1 gp)⟩
  obtain ⟨-,e,gl,ys⟩ := spareSplit reg sub (pe.1.mono_left jp) gg
  have qok : OK (u b) Q J A B T :=
    ⟨pass_shrink (hu b) ob.1 Subset.rfl jp,ob.2⟩
  obtain ⟨jl,bc⟩ := paidCut hu hw cap ca.1 cb.1 cj.1 e gl ys qok
  obtain ⟨t,l⟩ := exclusive hu hw cap e ca.1 cb.1 cj.1 jl d.2.2.symm bc
  have jpass := pass_shrink (hu c) hc.2.2.1 Subset.rfl jp
  have pass := (adv (hu c) t l A ⟨pass_le (hu c) le_rfl,hc.1,jpass⟩).2
  obtain ⟨pa,ha⟩ := strictDirect hu hw cap no d e ca cb cj jl bc ⟨hc.1,jpass,hc.2.1,pass⟩
  have pc := (strictDirect hu hw cap no ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩ e ca cb cj jl bc ha).1
  have low : EfxTwin.V (u b) Q < EfxTwin.V (u b) T := by
    by_contra! high
    obtain ⟨z,za,cmp⟩ := pa
    have oa := two.2.2.1
    have atp := (max_lt_iff.mp cmp).2.le.trans (oa.2.1 z za)
    exact nc ⟨a,b,c,P,Q,A,d,pe.1,pe.2.1,pe.2.2.2.2.1,by rw [pq],
      ⟨priceLe atp oa.2.2.1,oa.1⟩,oa.2.1,⟨priceLe high ob.2.2.1,ob.1⟩,ob.2.1,
      ⟨priceLe ct hc.1,hc.2.2.1⟩,hc.2.2.2⟩
  exact ⟨a,b,c,d,pa,pc,⟨fun _ h => (ob.2.1 _ h).trans low.le,
    fun _ h => (ob.2.2.1 _ h).trans low.le⟩,P,Q,two,hc,low,bad⟩

lemma directAligned (hu : ∀ i, Pos (u i)) (hw : Pos w)
    (cap : Cap u w (EfxTwin.V w T)) (no : ¬ Solved u w)
    (ca : Clean w T A) (cb : Clean w T B) (reg : Region R A B T)
    (nc : ¬ Complete u (fees u B T) (R ∪ A))
    (d : Apart a b c) (two : Two u a b P Q A B T)
    (hc : OK (u c) A B T P Q) (ct : EfxTwin.V (u c) T ≤ EfxTwin.V (u c) A) :
    Aligned u w A B T := by
  by_cases p : Pass w T P
  · by_cases q : Pass w T Q
    · have t : OK w T A B P Q := ⟨ca.2,cb.2,p,q⟩
      exact (no ⟨a,b,c,P,Q,A,B,T,d,two,hc,pay hw cb t,t⟩).elim
    exact directObjection hu hw cap no ca cb reg nc ⟨d.1.symm,d.2.2,d.2.1⟩ two.rev
      ⟨hc.1,hc.2.1,hc.2.2.2,hc.2.2.1⟩ ct q
  exact directObjection hu hw cap no ca cb reg nc d two hc ct p

lemma breakdown (hu : ∀ i, Pos (u i)) (hw : Pos w)
    (cap : Cap u w (EfxTwin.V w T)) (no : ¬ Solved u w)
    (ca : Clean w T A) (cb : Clean w T B) (reg : Region R A B T)
    (na : ¬ Complete u (fees u B T) (R ∪ A))
    (nb : ¬ Complete u (fees u A T) (R ∪ B))
    (un : ¬ Block u A B T) : Aligned u w A B T ∨ Aligned u w B A T := by
  unfold Block at un
  push Not at un
  obtain ⟨a,b,c,P,Q,d,two,h⟩ := un
  let t := EfxTwin.V (u c) T
  let x := EfxTwin.V (u c) A
  let y := EfxTwin.V (u c) B
  have fit (D : Bag m) (high : max x (max y t) ≤ EfxTwin.V (u c) D) : Seat (u c) D P Q :=
    ⟨fun g hg => (h P (by simp) g hg).trans high,fun g hg => (h Q (by simp) g hg).trans high⟩
  rcases le_total (max y t) x with lo|hi
  · have atp := (le_max_right _ _).trans lo
    exact .inl (directAligned hu hw cap no ca cb reg na d two
      ⟨pass_le (hu c) ((le_max_left _ _).trans lo),pass_le (hu c) atp,
       fit A (max_eq_left lo).le⟩ atp)
  rcases le_total t y with cmp|cmp
  · rw [max_eq_left cmp] at hi
    exact .inr (directAligned hu hw cap no cb ca reg.sw nb d two.sw
      ⟨pass_le (hu c) hi,pass_le (hu c) cmp,fit B (max_le hi (max_eq_left cmp).le)⟩ cmp)
  rw [max_eq_right cmp] at hi
  exact (noOrdinary hw cap ca cb no ⟨a,b,c,P,Q,T,d,two.rot.rot,pass_le (hu c) hi,
    pass_le (hu c) cmp,fit T (max_le hi (max_eq_right cmp).le)⟩).elim
end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_free_pair_classification {m : ℕ} {u : Rows m} {w : Row m} {R A B T : Bag m}
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : Clean w T A) (cb : Clean w T B) (reg : Region R A B T)
    (free : Free u A B T) (no : ¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (shut : ¬ Opening u R A B T) :
    (Block u A B T ∧ Private u A B T) ∨
      (¬ Block u A B T ∧ (Aligned u w A B T ∨ Aligned u w B A T)) := by
  by_cases bl : Block u A B T
  · exact .inl ⟨bl,privateNext hu reg bl free (noExtend hu hw reg ca cb cap)
      (fun x => shut (.inl (.inl x))) (fun x => shut (.inr (.inl (.inl x))))
      (fun x => shut (.inr (.inr (.inl x))))⟩
  exact .inr ⟨bl,breakdown hu hw cap (fun sol => no (EfxThreeFree.real sol)) ca cb reg
    (fun x => shut (.inr (.inl (.inr x)))) (fun x => shut (.inr (.inr (.inr x)))) bl⟩
