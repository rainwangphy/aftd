import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiniteProgram
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_layout_expansion_thin

Topic: combinatorics   Node: bf0c99946928

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

Two placements of the ordinary letters are linked if fillings sharing t letters in order must have identical order on the t remaining labels. If every layout set forcing fewer than a 1/M fraction of the layouts has at least k times its size in linked neighbors, then UTest.Thin t t k M holds for all orders on t marks.
-/

set_option maxHeartbeats 600000
namespace UGapNeighbors
open Finset UBound UGapSpin
variable {n : ℕ}

/-- Whenever both layouts are filled and share enough letters, the marks agree. -/
def Linked (S : Pool n) (p q : Word n) : Prop :=
  ∀ a b : Word n, Agree S p a → Agree S q b → S.card ≤ ulam_lcs n a b → Same a b S

/-- The target H contains every layout linked to any layout in A. -/
def Expansion (t k M : ℕ) : Prop :=
  ∀ n : ℕ, ∀ S : Pool n, S.card = t →
    ∀ A ⊆ reps S, ∀ H ⊆ reps S,
    (∀ p ∈ A, ∀ q ∈ reps S, Linked S p q → q ∈ H) →
    M * H.card < n.descFactorial (n-t) → k * A.card ≤ H.card

lemma fixed_image (S : Pool n) (w : Word n) (F : Fam n) (h : ∀ a ∈ F, Same a w S) :
    ∃ A ⊆ reps S, A.card = F.card ∧ ∀ p ∈ A, ∃ a ∈ F, Agree S p a := by
  classical
  choose g hg eq using rep_full S
  have inj : Set.InjOn g ↑F := by
    intro a ha b hb e
    have u := eq a
    rw [e] at u
    exact (u.trans (eq b).symm).fill ((h a ha).trans (h b hb).symm)
  refine ⟨F.image g,image_subset_iff.mpr (fun p _ => hg p),card_image_of_injOn inj,?_⟩
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact ⟨a,ha,(eq a).symm⟩

end UGapNeighbors
open Finset UBound UGapSpin UGapNeighbors

theorem ulam_layout_expansion_thin {t k M : ℕ} (expand : UGapNeighbors.Expansion t k M) :
    UTest.Thin t t k M := by
  classical
  intro n hn S st a b bad A B fa fb cross miss
  obtain ⟨X,xs,cx,fromA⟩ := UGapNeighbors.fixed_image S a A fa
  obtain ⟨Y,ys,cy,fromB⟩ := UGapNeighbors.fixed_image S b B fb
  have count : (reps S \ X).card = n.descFactorial (n-t) - A.card := by
    rw [card_sdiff_of_subset xs,cx,size_reps,st]
  rw [← cy,← count]
  apply expand n S st Y ys _ sdiff_subset _ (by rwa [count])
  intro p hp q hq link
  refine mem_sdiff.mpr ⟨hq,fun h => ?_⟩
  obtain ⟨u,hu,up⟩ := fromB p hp
  obtain ⟨v,hv,vq⟩ := fromA q h
  have big : S.card ≤ ulam_lcs n u v := by
    have cv : t ≤ ulam_lcs n v u := cross v hv u hu
    have o := dist_symm u v univ
    rw [dist_univ,dist_univ] at o
    omega
  have co := ((fa v hv).symm.trans (link u v up vq big).symm).trans (fb u hu)
  have d : UBound.dist a b S ≤ (∅ : Pool n).card := dist_le (by simpa using co)
  simp only [card_empty] at d
  omega
