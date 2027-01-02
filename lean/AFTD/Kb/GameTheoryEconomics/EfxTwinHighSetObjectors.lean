import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinUniqueSupport
import AFTD.Kb.GameTheoryEconomics.EfxTwinFreePairClassification
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfMinimumReturn
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxTwinSplitReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_twin_high_set_objectors

Topic: fair_division   Node: b6a63848b648

Provenance: helper lemma. OP-7, IN-3967. A minimizing partner with a prescribed high set. Reuse the descent of efx_twin_three_reserves via efx_twin_free_pair_classification, with the completion input of arXiv:2612.45371 Theorem 9(i) explicit.

Consider three positive additive helper rows and two copies of a positive additive row w. Three sets are free if two helpers can divide their complement in mutual EFX covering every deletion of the three. A set is high if w values it above T, clean if high with every deletion at most T. There is no entirely high free triple. There is no EFX solution and no clean set can be set aside with T with three helpers seated in EFX and covering T in full. Assume the implication from an EFX witness to completion for three positive rows at nonnegative floors. A witness is a partial allocation in EFX at floors with a holder weakly preferring her own seat to a second that pays her floor and covers all deletions of the third. Suppose A,B are high and free with T. At least one helper objects to A, valuing some deletion of it above T. If A is clean it has a clean partner J minimizing the sum of max(T,τ(J)) over rows among clean sets free with A,T, with τ the largest deletion value. At A,J,T either blocking holds with separate supporters or blocking fails with two strict supporters for A and the third covering both from T in the direct case of efx_twin_free_pair_classification. A strict supporter prefers a deletion of a high set to the other two full sets. Blocking means the missing helper in any seating realizing freedom values a deletion of an occupied seat above all the full reserves.
-/

set_option maxHeartbeats 1100000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {T A B J : Bag m}

/-- If the two strict votes coincide, the winning high set can be replaced
while fixing the losing high set, with a strictly smaller price sum. -/
lemma Aligned.replace (h : Aligned u w A B T) (hu : ∀ i, Pos (u i)) (hw : Pos w)
    (cap : Cap u w (EfxTwin.V w T)) (ca : Clean w T A) (cb : Clean w T B)
    (no : ¬ Solved u w) :
    ∃ J, Free u B J T ∧ Clean w T J ∧ Phi u T J < Phi u T A := by
  obtain ⟨a,b,c,d,-,-,-,P,Q,t,hc,-,bad⟩ := h
  unfold Pass at bad
  push Not at bad
  obtain ⟨g,gp,lt⟩ := bad
  obtain ⟨J,s,cj⟩ := selectClean lt
  have sub := s.trans_ssubset (erase_ssubset gp)
  obtain ⟨X,Y,seat,-⟩ := shrink hu (swapHolder d t hc) sub.1
  exact ⟨J,⟨_,_,X,Y,seat.sw⟩,cj,descent hw hu cap no d t ca cb cj sub hc⟩

lemma leastMate (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (no : ¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (nc : ¬ Covered u w T) (comp : Completion m) (ha : Clean w T A)
    (hb : EfxTwin.V w T < EfxTwin.V w B) (free : Free u A B T) :
    ∃ J, Free u A J T ∧ Clean w T J ∧
      (∀ H, Free u A H T → Clean w T H → Phi u T J ≤ Phi u T H) ∧
      ((Block u A J T ∧ Private u A J T) ∨ (¬ Block u A J T ∧ Aligned u w A J T)) := by
  classical
  obtain ⟨D,s,cd⟩ := selectClean hb
  have fd := trimPair hu free (Subset.refl A) s
  let G := univ.filter fun L : Bag m => Free u A L T ∧ Clean w T L
  obtain ⟨J,hj,low⟩ := G.exists_min_image (Phi u T)
    ⟨D,mem_filter.mpr ⟨mem_univ _,fd,cd⟩⟩
  obtain ⟨fj,cj⟩ := (mem_filter.mp hj).2
  have small (H : Bag m) (fh : Free u A H T) (ch : Clean w T H) : Phi u T J ≤ Phi u T H :=
    low H (mem_filter.mpr ⟨mem_univ _,fh,ch⟩)
  refine ⟨J,fj,cj,small,?_⟩
  obtain ⟨a,b,P,Q,t⟩ := fj
  have reg := region t.2.1
  have shut : ¬Opening u (P ∪ Q) A J T := fun x => nc (x.covered comp hu hw reg no cap ha cj)
  rcases efx_twin_free_pair_classification hu hw cap ha cj reg ⟨a,b,P,Q,t⟩ no shut with
    ok|⟨un,yes|bad⟩
  · exact .inl ok
  · exact .inr ⟨un,yes⟩
  obtain ⟨H,fh,ch,gt⟩ := bad.replace hu hw cap cj ha (fun sol => no (EfxThreeFree.real sol))
  exact (gt.not_ge (small H fh ch)).elim

def Objects (u : Rows m) (T A : Bag m) (i : I) := ¬ Pass (u i) T A

lemma cleanObject (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (no : ¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (nc : ¬ Covered u w T) (comp : Completion m) (ha : Clean w T A)
    (hb : EfxTwin.V w T < EfxTwin.V w B) (free : Free u A B T) :
    ∃ i, Objects u T A i := by
  obtain ⟨J,-,-,-,⟨-,a,-,-,-,x,-⟩|⟨-,a,-,-,-,x,-⟩⟩ := leastMate hu hw cap no nc comp ha hb free
  · exact ⟨a,x.fails⟩
  exact ⟨a,x.fails⟩
end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_high_set_objectors {m : ℕ} {u : Rows m} {w : Row m} {T A B : Bag m}
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (no : ¬ ∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (nc : ¬ Covered u w T) (comp : Completion m) (free : Free u A B T)
    (ha : EfxTwin.V w T < EfxTwin.V w A) (hb : EfxTwin.V w T < EfxTwin.V w B) :
    (∃ i, Objects u T A i) ∧
    (Pass w T A → ∃ J, Free u A J T ∧ Clean w T J ∧
      (∀ H, Free u A H T → Clean w T H → Phi u T J ≤ Phi u T H) ∧
      ((Block u A J T ∧ Private u A J T) ∨
       (¬ Block u A J T ∧ Aligned u w A J T ∧ Both (Objects u T A)))) := by
  constructor
  · obtain ⟨D,s,cd⟩ := selectClean ha
    obtain ⟨i,obj⟩ := cleanObject hu hw cap no nc comp cd hb (trimPair hu free s (Subset.refl B))
    exact ⟨i,fun p => obj (pass_shrink (hu i) p Subset.rfl s)⟩
  intro cl
  obtain ⟨J,fj,cj,lo,out⟩ := leastMate hu hw cap no nc comp ⟨ha,cl⟩ hb free
  refine ⟨J,fj,cj,lo,?_⟩
  rcases out with ⟨bl,p⟩|⟨un,h⟩
  · exact .inl ⟨bl,p⟩
  refine .inr ⟨un,h,?_⟩
  obtain ⟨a,b,c,d,x,y,-⟩ := h
  exact ⟨a,c,d.2.1,x.fails,y.fails⟩
