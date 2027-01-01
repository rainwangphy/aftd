import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinBonusReplacement
import AFTD.Kb.GameTheoryEconomics.EfxTwinSplitReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinEnlargement
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists

/-!
# efx_twin_every_good_exchange

Topic: fair_division   Node: 3dcaa7805dfc

Provenance: helper lemma. OP-7, IN-3872. A repeated-row exchange test by concentrating the deletion shortfall on each single good of T. The three-vote principle is an explicit assumption, motivated by arXiv:2612.45371 Proposition D.3.

There are three helpers and two copies of w, with positive additive values and no complete EFX allocation. A helper is seated when she passes every deletion test against all four other slots. Three bundles are free when two distinct helpers can be seated at the other slots of a partition. No three free bundles all beat T for w. A and B beat T for w, but no deletion of either does. At A,B,T at least one pair of seated helpers strictly prefers their own bundles to all three free sets. For every seating the missing helper prefers some occupied deletion to all three free sets. Assume T has positive value for w and all rows have distinct subset sums. At this number of goods assume the following voting principle for any positive three helper rows with distinct subset sums outside three specified nonempty free sets A,B,T. Suppose a seated pair strictly prefers their own bundles to all three sets and every missing helper in every seating prefers an occupied deletion to all three. Then the following three implications hold. If two helpers cover both higher sets A and B on deletion at T, either three helpers can be seated leaving A and B free or a proper enlargement of T is free alongside A and B. If two helpers at A cover B on deletion and T in full, either all three can be seated leaving B and T free or some proper enlargement of A is free alongside B and T. In this last implication all seated helpers in the conclusion must cover T in full. The same holds on exchanging A and B. Then either there is full coverage at T as in efx_twin_critical_coverage or the three roles in efx_twin_split_reduction are split and two distinct helpers each satisfy the following. For every good g of T, there is a subset D of T avoiding g and a set J outside A,B,T with J strictly cheaper than D for the twins but more valuable to this helper. Replacing D by J leaves the new set free with A and B. The exchange may depend on the helper and good.
-/

set_option maxHeartbeats 800000
namespace EfxThreeFree
open Finset EfxTwin
variable {m : ℕ} {w f s : Row m} {u : Rows m} {P Q A B T Y : Bag m} {a b c i j : I}

def Exchange (u : Rows m) (w : Row m) (A B T : Bag m) (i : I) :=
  ∀ g ∈ T, ∃ D J : Bag m, D ⊆ T.erase g ∧ Disjoint J (A ∪ B ∪ T) ∧
    EfxTwin.V w J < EfxTwin.V w D ∧ EfxTwin.V (u i) D < EfxTwin.V (u i) J ∧ Free u A B ((T \ D) ∪ J)

lemma account (v : Row m) (T Y : Bag m) :
    EfxTwin.V v (Y \ T) + EfxTwin.V v T = EfxTwin.V v (T \ Y) + EfxTwin.V v Y := by
  have e : Split (Y ∪ T) (Y \ T) T := by
    simp only [Split,disjoint_left,Finset.ext_iff,mem_sdiff,mem_union]
    grind
  have d : Split (Y ∪ T) (T \ Y) Y := by
    simp only [Split,disjoint_left,Finset.ext_iff,mem_sdiff,mem_union]
    grind
  exact (e.sum v).trans (d.sum v).symm

lemma spike (hu : ∀ j, Pos (u j)) (hw : Pos w)
    (inj : Function.Injective (EfxTwin.V w)) (ii : Function.Injective (EfxTwin.V (u i)))
    (no : ¬Solved u w) (cap : Cap u w (EfxTwin.V w T)) (ca : Clean w T A) (cb : Clean w T B)
    (bl : Block u A B T) (st : ∃ a b, Strong u a b A B T)
    (short : ¬Seat (u i) T A B) (ok : Seat (u j) T A B)
    (v : ∀ s, Bonus s (u i) A B T → PairVote (raiseAt u i s) A B T) :
    Exchange u w A B T i := by
  intro g hg
  let d := max (price (u i) T A) (price (u i) T B) - EfxTwin.V (u i) T
  let s : Row m := fun x => if x = g then d else 0
  have nn : 0 ≤ d := sub_nonneg.mpr (lePrice.trans (le_max_left _ _))
  have h : Bonus s (u i) A B T := by
    refine ⟨fun x => by unfold s; split <;> first | exact nn | exact le_rfl,
      fun x hx => if_neg (fun (h : x = g) => hx (h.symm ▸ hg)),?_⟩
    rw [show EfxTwin.V s T = d by simp [s,EfxTwin.V,additive_valuation,hg]]
    unfold d
    ring
  obtain ⟨a,b,P,Q,Y,_,seat,p,l,r,_⟩ := oneReplacement hu hw inj ii no cap ca cb bl st short ok h (v s h)
  have gy : g ∈ Y := by
    by_contra k
    simp [EfxTwin.V,s,additive_valuation,k] at p
  have e := seat.2.1
  have outside : Disjoint (Y \ T) (A ∪ B ∪ T) := by
    simp only [Pack,disjoint_left,mem_sdiff,mem_union] at e ⊢
    grind
  have eq : T \ (T \ Y) ∪ (Y \ T) = Y := by
    ext
    simp only [mem_sdiff,mem_union]
    tauto
  refine ⟨T \ Y,Y \ T,subset_erase.mpr ⟨sdiff_subset,fun k => (mem_sdiff.mp k).2 gy⟩,
    outside,?_,?_,by rw [eq]; exact ⟨a,b,P,Q,seat⟩⟩
  · linarith [account w T Y]
  · linarith [account (u i) T Y]
def Outside (u : Rows m) (A B T : Bag m) :=
  ∀ i P Q, Disjoint P (A ∪ B ∪ T) → Disjoint Q (A ∪ B ∪ T) → EfxTwin.V (u i) P = EfxTwin.V (u i) Q → P = Q

def VotePrinciple (m : ℕ) :=
  ∀ (v : Rows m) (A B T : Bag m), (∀ k, Pos (v k)) → A.Nonempty → B.Nonempty → T.Nonempty →
    Outside v A B T → Block v A B T → (∃ a b, Strong v a b A B T) → Votes v A B T

lemma raiseVotes (hu : ∀ k, Pos (u k)) (out : Outside u A B T)
    (na : A.Nonempty) (nb : B.Nonempty) (nt : T.Nonempty) (rule : VotePrinciple m)
    (h : Bonus s (u i) A B T) : PairVote (raiseAt u i s) A B T := by
  have pos (j) : Pos (raiseAt u i s j) := by
    intro g
    unfold raiseAt
    split
    · exact add_pos_of_pos_of_nonneg (hu j _) (h.1 _)
    exact hu j _
  have clear : Outside (raiseAt u i s) A B T := by
    intro j P Q dp dq e
    rw [h.off j (dp.mono_right subset_union_right),h.off j (dq.mono_right subset_union_right)] at e
    exact out j P Q dp dq e
  intro blocked strong
  exact (rule _ _ _ _ pos na nb nt clear blocked strong).1

lemma neOfPos (w : Row m) (T : Bag m) (h : 0 < EfxTwin.V w T) : T.Nonempty := by
  by_contra k
  rw [Finset.not_nonempty_iff_eq_empty.mp k] at h
  simp [EfxTwin.V,additive_valuation] at h
end EfxThreeFree

open EfxThreeFree EfxTwin

theorem efx_twin_every_good_exchange {m : ℕ} (u : Fin 3 → Fin m → ℝ) (w : Fin m → ℝ)
    (A B T : Finset (Fin m)) (hu : ∀ i g, 0 < u i g) (hw : ∀ g, 0 < w g)
    (inj : Function.Injective (additive_valuation w)) (ind : ∀ i, Function.Injective (additive_valuation (u i)))
    (cap : Cap u w (EfxTwin.V w T)) (ca : Clean w T A) (cb : Clean w T B)
    (no : ¬∃ σ, is_efx_goods ![u 0,u 1,u 2,w,w] σ)
    (bl : Block u A B T) (st : ∃ a b, Strong u a b A B T)
    (kt : 0 < EfxTwin.V w T) (rule : VotePrinciple m) :
    Covered u w T ∨ (SplitVotes u A B T ∧ ∃ a b, a ≠ b ∧
      Exchange u w A B T a ∧ Exchange u w A B T b) := by
  have na := neOfPos w A (kt.trans ca.1)
  have nb := neOfPos w B (kt.trans cb.1)
  have nt := neOfPos w T kt
  have out : Outside u A B T := fun i _ _ _ _ e => ind i e
  have vote := rule u A B T hu na nb nt out bl st
  have raised (i s) (h : Bonus s (u i) A B T) : PairVote (raiseAt u i s) A B T :=
    raiseVotes hu out na nb nt rule h
  rcases efx_twin_split_reduction u w A B T hu hw cap ca cb no vote with h|s
  · exact Or.inl h
  refine Or.inr ⟨s,?_⟩
  obtain ⟨a,b,c,d,x,y,z⟩ := s
  have bad : ¬Solved u w := fun p => no (EfxThreeFree.real p)
  exact ⟨a,b,d.1,spike hu hw inj (ind a) bad cap ca cb bl st (fun p => x.1 p.1) z.1 (raised a),
    spike hu hw inj (ind b) bad cap ca cb bl st (fun p => y.1 p.2) z.1 (raised b)⟩
