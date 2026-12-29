import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaProtectedPair
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaLastPairedBarrier
import AFTD.Kb.GameTheoryEconomics.MixedMannaFirstStepTop
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_preserved_comparisons

Topic: fair_division   Node: 655b38e08be3

Provenance: original. Related work: IN-3334. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Extend the projected frontier of mixed_manna_minimax_frontier and the opposite-failure crossing in mixed_manna_opposite_violations to failures witnessed at other allocations.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Allow arbitrary signs, including differences of sign within an item. For any three pairwise distinct agents i,j,k, there is a Pareto efficient assignment A giving i at least its minimax share, meaning some assignment has all three bundles valued by i at most U_i(A). For each ordered pair (a,b) of different agents define the following protection at A. Consider every assignment D that is either Pareto efficient or has the property that each item assigned to a with strictly negative value to a is nonpositive for all three agents. If D gives the third agent at least its own utility at A and has an EF1 failure from a toward b, then D gives a strictly less than its own utility at A. Both directions between i and k and both directions between j and k are protected. In addition, either i toward j or j toward i is protected.
-/

namespace MannaShield
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MannaLink MannaUnify MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B : Assignment m}
set_option maxHeartbeats 1000000

def admissible (v : Profile m) (B : Assignment m) (i : Fin 3) :=
  ∀ x, B x = i → v i x < 0 → ∀ l, v l x ≤ 0

theorem regular (b : efficient v B) : admissible v B i := by
  intro x hx r l
  by_contra! h
  have ne : l ≠ i := by rintro rfl; exact h.not_ge r.le
  obtain ⟨D,dl,di,d⟩ := MixedManna.transfer v B l i ne {x}
    (singleton_subset_iff.mpr (by simp [allocation_bundle,hx]))
  rw [sum_singleton] at dl di
  have up : value v B l l < value v D l l := by rw [dl]; exact lt_add_of_pos_right _ h
  refine b ⟨D,?_,l,up⟩
  intro k
  by_cases kl : k=l
  · subst k; exact up.le
  by_cases ki : k=i
  · subst k; rw [di]; linarith only [r]
  exact (d k kl ki).symm.le

theorem liftFailure (b : admissible v B i) (f : fails v B i j) : fails (clip v) B i j := by
  have eq (x : Fin m) (h : x ∈ allocation_bundle B i) : clip v i x = v i x := by
    unfold clip
    split
    · rfl
    next hx => exact max_eq_left (le_of_not_gt fun r => hx (b x (mem_filter.mp h).2 r))
  have e : value (clip v) B i i = value v B i i := sum_congr rfl eq
  constructor
  · rw [e]; exact f.1.trans_le (MannaLink.lower v B i j)
  intro x hx
  have he : (∑ y ∈ (allocation_bundle B i).erase x, clip v i y) =
      ∑ y ∈ (allocation_bundle B i).erase x, v i y :=
    sum_congr rfl fun y hy => eq y (mem_of_mem_erase hy)
  rw [he]
  exact (f.2 x hx).trans_le (sum_le_sum fun y _ => clip_point_le v i y)

def preserved (v : Profile m) (A : Assignment m) (i j k : Fin 3) :=
  ∀ D, (efficient v D ∨ admissible v D i) → own v k A ≤ own v k D →
    fails v D i j → own v i D < own v i A

theorem recover (a : efficient (clip v) A) (s : safeAt (clip v) A i j k) :
    preserved v A i j k := by
  intro D d dk f
  have g : admissible v D i := d.elim (fun h => regular h) id
  have l : own (clip v) k A ≤ own (clip v) k D :=
    (clip_eq v A a k).trans_le (dk.trans (clip_le v D k))
  exact ((clip_le v D i).trans_lt (s D l (liftFailure g f))).trans_eq (clip_eq v A a i)

end MannaShield
open MannaShield MannaBoundary MannaSplit MannaLink MixedManna

theorem mixed_manna_preserved_comparisons (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    ∃ A, efficient v A ∧ quota v i A ∧
      preserved v A i k j ∧ preserved v A k i j ∧
      preserved v A k j i ∧ preserved v A j k i ∧
      (preserved v A i j k ∨ preserved v A j i k) := by
  obtain ⟨A,a,q,b,c,d,e,f⟩ :=
    mixed_manna_protected_pair m (MannaUnify.clip v) (MannaUnify.clip_sign v) i j k ij jk ki
  exact ⟨A,reduceEff a,quotaOfClip a q,recover a b,recover a c,recover a d,recover a e,
    f.imp (recover a) (recover a)⟩
