import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinExteriorSize
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxTwinSplitReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinEnlargement
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions

/-!
# efx_twin_coverage_of_minimum_return

Topic: fair_division   Node: 1704264ada75

Provenance: helper lemma. OP-7, IN-3967. Replace the failed one-reserve step of efx_twin_coverage_of_one_active by a statement about all three original free sets at their minimizing pair. Keep arXiv:2612.45371 Theorem 9(i) as an explicit assumption.

For a fixed number of goods assume the three-return assertion below and completion from a witness for three positive rows at any nonnegative floors. For positive additive rows with distinct subset sums in each, consider the following three-return assertion. There are three helpers and two copies of w. R,A,B,T partition all goods. Three sets are free if two helpers can divide the rest in mutual EFX and cover all their deletions. A,B,T are free, and no free triple has all three w-values above w(T). Both A,B exceed w(T) with every deletion falling to at most w(T). At this T they minimize the sum over helpers and over X=A,B of the maximum of full T and the largest deletion value of X among all free triples satisfying the same w comparisons. In every seating realizing this triple the missing helper values some occupied deletion above all reserves. Return T, A or B to R at the respective rowwise floors max(τ(A),τ(B)), max(T,τ(B)), max(T,τ(A)), where τ is maximum deletion value, zero on the empty set. Write F and L for the maximum and minimum of these floors and M for the maximum full reserve value. Assume exclusive supporters, one valuing a deletion of A above full B and T, another a deletion of B above A and T, the last T above A and B. Every prescribed pair has shortest disjoint seats on R in mutual EFX strictly above M, leaving one or two goods unused. Every deletion of each seat is worth at most M to its holder. Each holder values the other seat below F and the missing helper values both seats below L. R has at least five goods, T at least two. At most one helper can afford a singleton in R at F, and then R has size five. The assertion is that some return permits either complete EFX or an EFX witness at its stated floors. A witness requires a partial allocation at the floors where a helper weakly prefers her own seat to a second seat that would pay her floor and cover all deletions of the third. Now suppose the initial hypotheses up to and including blocking hold, T is nonempty and complete EFX fails for the five agents. Without assuming exclusivity or the exterior restrictions, there is a set above T for w with all deletions at most T for w, free alongside T with all three helpers seated in EFX and covering T in full.
-/

set_option maxHeartbeats 1200000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T A B : Bag m}

/-- Can one of the three returns be used at the minimizing pair?
The hypothesis on the common row keeps the original vacancy order. -/
def MinimumReturn (m : ℕ) :=
  ∀ (u : Rows m) (w : Row m) (R A B T : Bag m),
    (∀ i, Pos (u i)) → Pos w → (∀ i, Function.Injective (EfxTwin.V (u i))) →
    Function.Injective (EfxTwin.V w) → Region R A B T → Cap u w (EfxTwin.V w T) →
    Minimum u w T A B → Block u A B T → Private u A B T →
    AllPrivate u R A B T → 5 ≤ R.card → 2 ≤ T.card →
    (∀ i j, i ≠ j → Atom u (highest u A B T) R i → ¬ Atom u (highest u A B T) R j) →
    (∀ i, Atom u (highest u A B T) R i → R.card = 5) →
    Opening u R A B T

lemma completeFull (hu : ∀ i, Pos (u i)) (reg : Region R A B T)
    (h : Complete u (fees u B T) (R ∪ A)) : Fill u B T := by
  obtain ⟨a,b,c,P,Q,Z,d,pq,pz,qz,tot,x,y,r,s,t,v⟩ := h
  obtain ⟨pa,pb⟩ := payFee (hu a) x.1
  obtain ⟨qa,qb⟩ := payFee (hu b) r.1
  obtain ⟨za,zb⟩ := payFee (hu c) t.1
  exact ⟨a,b,c,P,Q,Z,d,⟨⟨d.1,reg.rot.put pq pz qz tot,⟨x.2,y,pb⟩,r.2,s,qb⟩,pa,qa⟩,
    za,zb.1,zb.2,t.2,v⟩

lemma Opening.covered (h : Opening u R A B T) (comp : Completion m)
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (reg : Region R A B T)
    (no : ¬∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (cap : Cap u w (EfxTwin.V w T)) (ca : Clean w T A) (cb : Clean w T B) :
    Covered u w T := by
  have bad := noOrdinary hw cap ca cb (fun t => no (EfxThreeFree.real t))
  rcases h with (x|x)|(x|x)|(x|x)
  · exact (bad (payOrd hu comp reg x)).elim
  · exact (bad (completeOrd hu reg x)).elim
  · exact completeLabel cb (payFull hu comp reg x)
  · exact completeLabel cb (completeFull hu reg x)
  · exact completeLabel ca (payFull hu comp reg.sw x)
  exact completeLabel ca (completeFull hu reg.sw x)
end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_coverage_of_minimum_return {m : ℕ} (comp : Completion m) (step : MinimumReturn m)
    (u : Rows m) (w : Row m) (T A B : Bag m)
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (inj : ∀ i, Function.Injective (EfxTwin.V (u i)))
    (iw : Function.Injective (EfxTwin.V w)) (nt : T.Nonempty)
    (no : ¬∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (cap : Cap u w (EfxTwin.V w T)) (mn : Minimum u w T A B) (bl : Block u A B T) :
    Covered u w T := by
  obtain ⟨a,b,P,Q,s⟩ := mn.1
  have reg := region s.2.1
  have ca := mn.2.1
  have cb := mn.2.2.1
  suffices h : Opening u (P ∪ Q) A B T from h.covered comp hu hw reg no cap ca cb
  rcases efx_twin_private_markets u w _ _ _ _ hu hw inj nt reg bl mn.1 ca cb cap with op|⟨priv,h,all⟩
  · exact op
  have pr : Prescribed u (peaks u A B T) (P ∪ Q) :=
    fun i j ne => stSupport reg (prescribe hu bl mn.1 i j ne)
  obtain ⟨size,t,one,limit⟩ := efx_twin_exterior_size h pr
  exact step u w _ _ _ _ hu hw inj iw reg cap mn bl priv all size t one limit
