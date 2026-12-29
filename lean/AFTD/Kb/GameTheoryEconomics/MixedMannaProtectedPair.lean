import AFTD.Prelude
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
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_protected_pair

Topic: fair_division   Node: 8d3116c9cd46

Provenance: original. Related work: IN-3334. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Extend the projected frontier of mixed_manna_minimax_frontier and the opposite-failure crossing in mixed_manna_opposite_violations to failures witnessed at other allocations.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume every item has weakly common signs across agents. For any three pairwise distinct agents i,j,k, there is a Pareto efficient assignment A giving i at least its minimax share, meaning some assignment has all three bundles valued by i at most U_i(A). For each ordered pair (a,b) of different agents define the following protection at A. Every assignment D, including inefficient ones, with an EF1 failure from a toward b and giving the third agent at least its own utility at A gives a strictly less than its own utility at A. Both directions between i and k and both directions between j and k are protected. In addition, either i toward j or j toward i is protected.
-/

namespace MannaShield
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MannaLink MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B : Assignment m} {t : ℝ}
set_option maxHeartbeats 1200000

def safeAt (v : Profile m) (A : Assignment m) (i j k : Fin 3) :=
  clears v k i j (own v k A) A

theorem incoming (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (b : edge v i j k t B) (h : covers v i t) : safeAt v B j i k := by
  intro A ka f
  by_contra! high
  obtain ⟨W,up,both,w,eq⟩ := MannaThird.parts v j i k ij.symm ki.symm jk.symm A f
  obtain ⟨l,d⟩ := h W
  rcases MannaGuards.cover i j k l ij jk ki with he|he|he <;> subst l
  · exact up.not_ge ((b.2.2 W d (high.trans up.le) (ka.trans w.ge)).1.trans high)
  · let D := Equiv.swap i j ∘ W
    have di : allocation_bundle D i = allocation_bundle W j := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i j) W j
    have dj : allocation_bundle D j = allocation_bundle W i := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i j) W i
    have dk : allocation_bundle D k = allocation_bundle W k := by
      simpa only [Equiv.swap_apply_of_ne_of_ne ki jk.symm] using bundle_relabel (Equiv.swap i j) W k
    have hi : t ≤ own v i D := by simpa only [own,value,di] using d
    have hj : own v j A < own v j D := by simpa only [own,value,dj] using both
    have hk : own v k A ≤ own v k D := by simpa only [own,value,dk] using w.ge
    exact hj.not_ge ((b.2.2 D hi (high.trans hj.le) (ka.trans hk)).1.trans high)
  obtain ⟨D,g,dj,di⟩ := MannaCrest.flip v A j i k ij.symm ki.symm jk.symm f
  have hi : t ≤ own v i D := by
    rw [di]
    linarith only [MannaGuarantee.total v i j k ij jk ki A,MannaGuarantee.total v i j k ij jk ki W,d,eq]
  exact (b.1.2.1 D hi g).not_ge (high.trans dj.ge)

theorem miss (h : ¬ safeAt v A i j k) :
    ∃ D, fails v D i j ∧ own v i A ≤ own v i D ∧ own v k A ≤ own v k D := by
  unfold safeAt clears at h
  push Not at h
  obtain ⟨D,dk,f,di⟩ := h
  exact ⟨D,f,di,dk⟩

theorem opposite (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (e : efficient v B) : safeAt v B i j k ∨ safeAt v B j i k := by
  by_contra! h
  obtain ⟨A,f,ia,ka⟩ := miss h.1
  obtain ⟨D,g,jd,kd⟩ := miss h.2
  obtain ⟨C,ci,cj,ck⟩ := MannaCycle.crossing v hs i j k ij jk ki A D f g
  apply e
  refine ⟨C,?_,i,ia.trans_lt ci⟩
  intro l
  rcases MannaGuards.cover i j k l ij jk ki with h|h|h <;> subst l
  · exact ia.trans ci.le
  · exact jd.trans cj.le
  exact (le_min ka kd).trans ck

theorem direction (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (q : qual v i j k A) (top : ∀ D, qual v i j k D → own v i D ≤ own v i A)
    (e : endpoint v i j k A B) :
    safeAt v B i j k ∧ safeAt v B j i k ∧ safeAt v B j k i ∧ safeAt v B k j i := by
  refine ⟨?_,fun D h f => above hs ij jk ki q e D f h,?_,?_⟩
  · intro D dk f
    by_contra! hi
    have gt := e.1.1.trans_le hi
    exact gt.not_ge (top D ⟨f,fun W g r => (e.1.2 W g (gt.trans r)).trans_le dk⟩)
  · exact fun D h f => jHigh hs ij jk ki e D f (e.1.1.trans_le h)
  · exact fun D h f => e.1.2 D f (e.1.1.trans_le h)

def pairAt (v : Profile m) (A : Assignment m) (i j k : Fin 3) :=
  safeAt v A i k j ∧ safeAt v A k i j ∧ safeAt v A k j i ∧ safeAt v A j k i ∧
  (safeAt v A i j k ∨ safeAt v A j i k)

theorem prescribed (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    ∃ A, efficient v A ∧ quota v i A ∧ pairAt v A i j k := by
  obtain ⟨t,h,D,d⟩ := minimum v i
  obtain ⟨B,b⟩ := (mixed_manna_minimax_frontier m v hs i j k ij jk ki t h).1
  have w := b.1.1
  by_cases ib : safeAt v B i k j
  · exact ⟨B,b.2.1,⟨D,fun l => (d l).trans w⟩,ib,incoming ki.symm jk.symm ij.symm b.swap h,
      fun G a f => b.1.2.2 G (w.trans a) f,fun G a f => b.1.2.1 G (w.trans a) f,
      Or.inr (incoming ij jk ki b h)⟩
  obtain ⟨X,f,xi,xj⟩ := miss ib
  have q : qual v i k j X := ⟨f,fun C g r => (b.1.2.1 C
    ((w.trans xi).trans r.le) g).trans_le xj⟩
  obtain ⟨A,a,top⟩ := chooseMax (qual v i k j) (own v i) ⟨X,q⟩
  obtain ⟨E,e⟩ := existsEnd jk.symm ij.symm a
  have quotaE : quota v i E :=
    ⟨D,fun l => (((d l).trans w).trans xi).trans ((top X q).trans e.1.1.le)⟩
  obtain ⟨u,r,s,z⟩ := direction hs ki.symm jk.symm ij.symm a top e
  exact ⟨E,e.2.1,quotaE,u,r,s,z,opposite hs ij jk ki e.2.1⟩

end MannaShield

open MannaShield MannaBoundary MannaSplit MannaLink MixedManna

theorem mixed_manna_protected_pair (m : ℕ) (v : Fin 3 → Fin m → ℝ) (hs : MannaCycle.same v)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    ∃ A, efficient v A ∧ quota v i A ∧ pairAt v A i j k := by
  exact prescribed hs ij jk ki
