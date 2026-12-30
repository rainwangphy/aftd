import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaCutPartition
import AFTD.Kb.GameTheoryEconomics.MixedMannaIncomingSwitch
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoJointRise
import AFTD.Kb.GameTheoryEconomics.MixedMannaTwoQuotaFailures
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfForwardCuts
import AFTD.Kb.GameTheoryEconomics.MixedMannaProtectedPair
import AFTD.Kb.GameTheoryEconomics.MixedMannaOutsiderExposure
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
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
# mixed_manna_incoming_quota

Topic: fair_division   Node: 9d6209dc594e

Provenance: helper lemma. IN-3546, OP-13, arXiv:1807.10684, Theorem 2. Structural step toward mixed_manna_stage_triangle. See state/campaigns/manna3546/NOTES.md.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Suppose W has a failure from j toward i and P a failure from k toward i with k strictly better off at W than at P, and j strictly better off at P than at W. There is an efficient allocation D giving each source strictly more than at its own failure, and maximizing i subject to these two strict bounds. Agent i reaches its minimax share and clears both possible terminal restrictions on i for the other two designations. In every i toward j failure with k strictly above its level at P, i gets strictly less than at D, and similarly with j and k exchanged.
-/

namespace MannaTarget
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MannaLink MannaTrack MannaShield MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B D P W : Assignment m}
set_option maxHeartbeats 1100000

def maxTarget (v : Profile m) (i j k : Fin 3) (W P D : Assignment m) : Prop :=
  ∀ Z, own v j W < own v j Z → own v k P < own v k Z → own v i Z ≤ own v i D

lemma maxTarget.rev (t : maxTarget v i j k W P D) : maxTarget v i k j P W D :=
  fun Z k' j' => t Z j' k'

lemma project (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (w : fails v W j i) (l : own v k P < own v k W) (t : maxTarget v i j k W P D) :
    ∀ X, fails v X i j → own v k P < own v k X → own v i X < own v i D := by
  intro X g x
  obtain ⟨Z,zi,zj,zk⟩ := MannaCycle.crossing v hs i j k ij jk ki X W g w
  exact zi.trans_le (t Z zj ((lt_min x l).trans_le zk))

lemma impose (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (w : fails v W j i) (p : fails v P k i)
    (l : own v k P < own v k W) (r : own v j W < own v j P)
    (t : maxTarget v i j k W P D) : holds v k j i D := by
  intro X E e Y f y
  rcases lt_or_ge (own v j X) (own v j W) with h|h
  · have z := jHigh hs jk ki ij e.2.1 P p (h.trans r)
    exact (e.2.1.1.2 Y f y).trans (project hs ij jk ki w l t E e.2.2 z)
  exact project hs ki.symm jk.symm ij.symm p r t.rev Y f (h.trans_lt y)

lemma share (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (w : fails v W j i) (l : own v k P < own v k W) (t : maxTarget v i j k W P D)
    (small : value v W i k ≤ own v i D) : quota v i D := by
  obtain ⟨T,tj,ti,tk,h⟩ := MannaThird.parts v j i k ij.symm ki.symm jk.symm W w
  refine ⟨T,?_⟩
  intro a
  rcases MannaGuards.cover i j k a ij jk ki with z|z|z <;> subst a
  · exact t T tj (l.trans_eq tk.symm)
  · let Z := Equiv.swap j i ∘ T
    have zi : allocation_bundle Z i = allocation_bundle T j := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap j i) T j
    have zj : allocation_bundle Z j = allocation_bundle T i := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap j i) T i
    have zk : allocation_bundle Z k = allocation_bundle T k := by
      simpa only [Equiv.swap_apply_of_ne_of_ne jk.symm ki] using bundle_relabel (Equiv.swap j i) T k
    have a : own v j W < own v j Z := by simpa only [own,value,zj] using ti
    have b : own v k P < own v k Z := by simpa only [own,value,zk] using l.trans_eq tk.symm
    simpa only [own,value,zi] using t Z a b
  · linarith only [MannaGuarantee.total v i j k ij jk ki T,
      MannaGuarantee.total v i j k ij jk ki W,h,small]

lemma quotaTarget (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (w : fails v W j i) (p : fails v P k i)
    (l : own v k P < own v k W) (r : own v j W < own v j P)
    (t : maxTarget v i j k W P D) : quota v i D := by
  by_cases h : value v W i k ≤ own v i D
  · exact share ij jk ki w l t h
  apply share ki.symm jk.symm ij.symm p r t.rev
  by_contra! high
  obtain ⟨X,f,x,u⟩ := MannaCrest.flip v W j i k ij.symm ki.symm jk.symm w
  obtain ⟨Y,g,y,z⟩ := MannaCrest.flip v P k i j ki ij jk p
  obtain ⟨Z,zj,zk,zi⟩ := MannaCycle.crossing v hs j k i jk ki ij X Y f g
  exact ((lt_min ((lt_of_not_ge h).trans_eq u.symm) (high.trans_eq z.symm)).trans_le zi).not_ge
    (t Z (x.symm.trans_lt zj) (y.symm.trans_lt zk))

end MannaTarget
open MannaTarget MannaBoundary MannaSplit MannaLink MannaTrack MixedManna

theorem mixed_manna_incoming_quota (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (W P : Fin m → Fin 3) (w : fails v W j i) (p : fails v P k i)
    (l : own v k P < own v k W) (r : own v j W < own v j P) :
    ∃ D, efficient v D ∧ own v k P < own v k D ∧ own v j W < own v j D ∧
      maxTarget v i j k W P D ∧ quota v i D ∧ holds v k j i D ∧ holds v j k i D ∧
      (∀ X, fails v X i j → own v k P < own v k X → own v i X < own v i D) ∧
      (∀ X, fails v X i k → own v j W < own v j X → own v i X < own v i D) := by
  obtain ⟨R,rj,rk⟩ := MannaBoundary.raise_own v W j i k jk ki.symm w
  obtain ⟨Z,⟨zj,zk⟩,best⟩ := chooseMax
    (fun Z => own v j W < own v j Z ∧ own v k P < own v k Z)
    (own v i) ⟨R,rj,l.trans_eq rk⟩
  obtain ⟨D,e,u⟩ := improve v Z
  have t : maxTarget v i j k W P D := fun Y yj yk => (best Y ⟨yj,yk⟩).trans (u i)
  exact ⟨D,e,zk.trans_le (u k),zj.trans_le (u j),t,quotaTarget hs ij jk ki w p l r t,
    impose hs ij jk ki w p l r t,impose hs ki.symm jk.symm ij.symm p w r l t.rev,
    project hs ij jk ki w l t,project hs ki.symm jk.symm ij.symm p r t.rev⟩
