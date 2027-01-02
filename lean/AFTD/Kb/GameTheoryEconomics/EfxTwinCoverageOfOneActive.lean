import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinSplitReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_twin_coverage_of_one_active

Topic: fair_division   Node: a40d923e7808

Provenance: helper lemma. OP-7, IN-3918. OP-7 reduction from efx_twin_exclusive_reserves. Use arXiv:2612.45371, Theorem 9(i) as an explicit hypothesis, together with a separate conjectured three-helper statement. No claim of unconditional five-agent existence.

Three helpers have positive additive rows. Two additional agents share a positive row w. In a partition of all goods into five sets, a triple is free if two distinct helpers can receive the other two sets and cover all one-good deletions from every other set. Take free A,B,T with A and B each worth more than T to w but all their one-good deletions worth at most T. No three free sets all beat T for w. Whenever two helpers are seated with A,B,T free, the missing helper values some deletion of an occupied bundle above each of A,B,T. Assume that T is nonempty, the helpers have distinct subset sums, and there is no five-agent complete EFX allocation. At T the pair A,B minimizes the sum over helpers and over those two sets of the larger of the full value of T and the largest one-good deletion value of the set, among free triples with T fixed and the same w comparisons. A witness on a set of goods is a partial EFX allocation to all three helpers meeting specified utility floors, where one helper weakly prefers her own seat to a second seat and could meet her own floor and cover all deletions of the third seat with that second seat. Completion means that whenever such a witness exists, there is a complete EFX allocation of the specified goods to the helpers meeting the floors, allowing redistribution. This is assumed for all positive helper rows and all nonnegative floors on any subset of the goods. Also assume the following one-active completion statement at the same number of goods. Let R,T be disjoint sets of goods with T nonempty. Three helpers a,b,c have positive additive values with distinct subset sums in each row. The prescribed floors exceed the values of T to a and b and equal the value of T to c. No floor is attained by any subset of R for that row. Helpers a,b can divide R in mutual EFX strictly above their floors. In every such division by any two helpers the missing helper values an occupied deletion strictly above her floor. Whenever any two helpers receive disjoint parts of R in mutual EFX meeting their floors, for every unused good g of R at least one helper fails a deletion test against T with g added. Then there is a complete EFX division of R and T among the three meeting those floors. Under these assumptions the conclusion of efx_twin_critical_coverage holds. There is a set worth more than T to w whose one-good deletions are all worth at most T, free alongside T with all three helpers seated and covering T in full.
-/

set_option maxHeartbeats 1200000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T A B : Bag m} {a b c : I}

def ActiveCompletion (m : ℕ) : Prop :=
  ∀ (u : Rows m) (F : I → ℝ) (R T : Bag m) (a b c : I),
  Apart a b c → (∀ i, Pos (u i)) → (∀ i, Function.Injective (EfxTwin.V (u i))) →
  T.Nonempty → Disjoint R T →
  EfxTwin.V (u a) T < F a → EfxTwin.V (u b) T < F b → EfxTwin.V (u c) T = F c →
  (∀ i X, X ⊆ R → EfxTwin.V (u i) X ≠ F i) →
  (∃ P Q, Support u R F a b P Q) →
  (∀ i j k P Q, Apart i j k → Support u R F i j P Q → F k < score (u k) P Q) →
  Omit u F R T → Complete u F (R ∪ T)

noncomputable def highest (u : Rows m) (A B T : Bag m) (i : I) :=
  max (EfxTwin.V (u i) T) (costs u A B i)

lemma highPay (i : I) : EfxTwin.V (u i) T ≤ highest u A B T i := le_max_left _ _
lemma costPay (i : I) : costs u A B i ≤ highest u A B T i := le_max_right _ _
lemma underPeak (hu : ∀ i, Pos (u i)) (i : I) :
    highest u A B T i ≤ peaks u A B T i :=
  max_le ((le_max_right _ _).trans (le_max_right _ _)) (cost_peak (hu i))

lemma favorite (k : Sole (u a) A B T) : EfxTwin.V (u a) T < highest u A B T a := by
  obtain ⟨z,hz,p⟩ := k
  exact (max_lt_iff.mp p).2.trans_le (((erasePrice hz).trans (le_max_left _ _)).trans (costPay a))

lemma missed {f : Row m} (_pf : Pos f) (d : Disjoint R A) (ix : Function.Injective (EfxTwin.V f))
    (z : 0 < price f ∅ A) {X : Bag m} (xr : X ⊆ R) :
    EfxTwin.V f X ≠ price f ∅ A := by
  intro e
  have mem := max'_mem (insert (EfxTwin.V f ∅) (A.image (fun g => EfxTwin.V f (A.erase g)))) (insert_nonempty _ _)
  change price f ∅ A ∈ _ at mem
  rw [← e] at mem z
  have nx : X.Nonempty := by
    by_contra ne
    rw [not_nonempty_iff_eq_empty.mp ne] at z
    simp [EfxTwin.V,additive_valuation] at z
  rcases mem_insert.mp mem with eq|img
  · exact nx.ne_empty (ix eq)
  obtain ⟨g,_,eq⟩ := mem_image.mp img
  obtain ⟨y,hy⟩ := nx
  have hy' := hy
  rw [← ix eq] at hy'
  exact disjoint_left.mp d (xr hy) (mem_of_mem_erase hy')

lemma distinctPrice (hu : ∀ i, Pos (u i)) (inj : ∀ i, Function.Injective (EfxTwin.V (u i)))
    (reg : Region R A B T) (nt : T.Nonempty) (i) (X : Bag m) (s : X ⊆ R) :
    EfxTwin.V (u i) X ≠ highest u A B T i := by
  have p : 0 < EfxTwin.V (u i) T := by
    have h := sm (hu i) (empty_ssubset.mpr nt)
    simpa [EfxTwin.V,additive_valuation] using h
  have l : 0 < highest u A B T i := p.trans_le (highPay _)
  unfold highest costs score at l ⊢
  rcases le_total (max (price (u i) ∅ A) (price (u i) ∅ B)) (EfxTwin.V (u i) T) with h|h
  · rw [max_eq_left h]
    intro k
    obtain ⟨x,hx⟩ := nt
    exact disjoint_left.mp reg.last (s ((inj i k).symm ▸ hx)) hx
  rw [max_eq_right h] at l ⊢
  rcases le_total (price (u i) ∅ B) (price (u i) ∅ A) with e|e
  · rw [max_eq_left e] at l ⊢
    exact missed (hu i) reg.rot.last (inj i) l s
  rw [max_eq_right e] at l ⊢
  exact missed (hu i) reg.sw.rot.last (inj i) l s

lemma atPeak (hu : ∀ i, Pos (u i)) (inj : ∀ i, Function.Injective (EfxTwin.V (u i)))
    (reg : Region R A B T) (nt : T.Nonempty) (bl : Block u A B T)
    (free : Free u A B T) (om : Omit u (costs u A B) R T)
    (active : ActiveCompletion m) (privateCase : Private u A B T) :
    Complete u (costs u A B) (R ∪ T) := by
  obtain ⟨a,b,c,d,l,r,t⟩ := privateCase
  have eq : highest u B A T = highest u A B T := by
    funext i
    unfold highest costs
    rw [score_swap]
  have first := favorite l
  have second := favorite r
  rw [eq] at second
  have last : EfxTwin.V (u c) T = highest u A B T c := by
    apply le_antisymm (highPay c)
    apply max_le le_rfl
    exact (payCosts (hu c) ((sm (hu c)).monotone (empty_subset T))).2
      ⟨pass_le (hu c) (max_lt_iff.mp t).1.le,pass_le (hu c) (max_lt_iff.mp t).2.le⟩
  have start : ∃ P Q, Support u R (highest u A B T) a b P Q := by
    obtain ⟨P,Q,s⟩ := stSupport reg (prescribe hu bl free a b d.1)
    exact ⟨P,Q,s.1,(underPeak hu a).trans_lt s.2.1,(underPeak hu b).trans_lt s.2.2.1,s.2.2.2⟩
  have op : Omit u (highest u A B T) R T := by
    intro i j X Y g ne dis sub gg x y
    exact om i j X Y g ne dis sub gg ⟨(costPay i).trans x.1,x.2⟩ ⟨(costPay j).trans y.1,y.2⟩
  obtain ⟨i,j,k,P,Q,Z,e,pq,pz,qz,tot,x,y,o,h,s,wk⟩ :=
    active u _ R T a b c d hu inj nt reg.last first second last (distinctPrice hu inj reg nt) start
      (fun _ _ _ _ _ ijk st => (underPeak hu _).trans_lt
        (obstruct bl ijk (seated hu reg ijk.1 costPay highPay st))) op
  exact ⟨i,j,k,P,Q,Z,e,pq,pz,qz,tot,⟨(costPay i).trans x.1,x.2⟩,y,
    ⟨(costPay j).trans o.1,o.2⟩,h,⟨(costPay k).trans s.1,s.2⟩,wk⟩
end EfxSpare

open EfxSpare EfxThreeFree EfxTwin Finset

theorem efx_twin_coverage_of_one_active {m : ℕ} (comp : Completion m) (active : ActiveCompletion m)
    (u : Rows m) (w : Row m) (T A B : Bag m)
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (inj : ∀ i, Function.Injective (EfxTwin.V (u i)))
    (nt : T.Nonempty) (no : ¬∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (cap : Cap u w (EfxTwin.V w T)) (mn : Minimum u w T A B) (bl : Block u A B T) :
    Covered u w T := by
  have ca := mn.2.1
  have cb := mn.2.2.1
  have free := mn.1
  obtain ⟨a,b,P,Q,s⟩ := mn.1
  have reg := region s.2.1
  have noOrd := noOrdinary hw cap ca cb (fun k => no (EfxThreeFree.real k))
  rcases efx_twin_exclusive_reserves u w _ A B T hu hw reg bl free ca cb cap with h|h|h|h
  · exact (noOrd (payOrd hu comp reg h)).elim
  · exact completeLabel cb (payFull hu comp reg h)
  · exact completeLabel ca (payFull hu comp reg.sw h)
  exact (noOrd (completeOrd hu reg
    (atPeak hu inj reg nt bl free (noExtend hu hw reg ca cb cap) active h.1))).elim
