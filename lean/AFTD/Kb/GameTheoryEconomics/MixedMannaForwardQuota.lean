import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoJointRise
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoReverseStages
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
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
# mixed_manna_forward_quota

Topic: fair_division   Node: 3223877aea32

Provenance: helper lemma. IN-3398, OP-13, arXiv:1807.10684. Step toward mixed_manna_stage_triangle, combining mixed_manna_no_joint_rise and mixed_manna_no_reverse_stages.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Fix any maximal ready stages A for i and B for j with a failure i toward j at A. At every allocation D, even inefficient, failing j toward k at a j utility at least that of B, the value k assigns to the i bundle at D is strictly less than the k utility at B. If D also strictly beats the i utility at A, there exists an allocation W with a qualified failure k toward i, strictly larger j utility than D, the readiness condition on k from all terminal i toward j records, and k utility at least the minimax share of k. No failure is required at B.
-/

namespace MannaForward
open MannaBoundary MannaSplit MannaTrack MannaLink MannaGuarantee MannaSweep MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C D E : Assignment m}
set_option maxHeartbeats 900000

theorem exitOrRaise (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (p : qual v i j k A) (h : holds v i j k A) (q : quota v i A)
    (e : endpoint v i j k A B) :
    terminal v i j k A B ∨ ready v i j k B := by
  by_cases ng : fails v B k i
  · exact Or.inl ⟨p,e,ng⟩
  right
  obtain ⟨D,d⟩ := q
  refine ⟨⟨e.2.1,⟨le_rfl,?_,?_⟩,⟨D,fun l => (d l).trans e.1.1.le⟩,?_⟩,
    reverseHold hs ij jk ki h p.1 e,chainHold hs ij jk ki p e⟩
  · exact fun C h g => jHigh hs ij jk ki e C g (e.1.1.trans_le h)
  · exact fun C h g => e.1.2 C g (e.1.1.trans_le h)
  · intro x y g
    have xy : x ≠ y := by rintro rfl; exact lt_irrefl _ g.1
    rcases MannaGuards.cover i j k x ij jk ki with h|h|h <;> subst x
    · rfl
    · rcases MannaGuards.cover i j k y ij jk ki with h|h|h <;> subst y
      · exact ((lt_irrefl _) (above hs ij jk ki p e B g le_rfl)).elim
      · exact (xy rfl).elim
      · exact ((lt_irrefl _) (jHigh hs ij jk ki e B g e.1.1)).elim
    · rcases MannaGuards.cover i j k y ij jk ki with h|h|h <;> subst y
      · exact (ng g).elim
      · exact ((lt_irrefl _) (e.1.2 B g e.1.1)).elim
      · exact (xy rfl).elim

theorem reverse (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j) (b : maximal v j k i B)
    (g : fails v D j i) (dj : own v j B ≤ own v j D) (h : holds v j i k D) :
    ∃ W, fails v W k i ∧ own v j D < own v j W ∧ own v k D ≤ own v k W := by
  by_contra! no
  have p : qual v j i k D := ⟨g,no⟩
  obtain ⟨U,u⟩ := b.1.1.2.2.1
  obtain ⟨E,e⟩ := MannaTrack.result hs ij jk ki a f
  obtain ⟨F,d⟩ := existsEnd ki.symm jk.symm p
  rcases exitOrRaise hs ij.symm ki.symm jk.symm p h
    ⟨U,fun l => (u l).trans dj⟩ d with t|r
  · have m := reverseStep hs ij jk ki a.1.2.1 f t
    have n := reverseStep hs ij.symm ki.symm jk.symm h g e
    exact (e.2.1.1.2 F t.2.2 m).not_ge (d.1.2 E e.2.2 n).le
  · exact (dj.trans_lt d.1.1).not_ge (b.2 F r.swap)

theorem bound (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j)
    (g : fails v D j k) (di : own v i A < own v i D) :
    ∃ W, fails v W k i ∧ own v j D < own v j W ∧ holds v j i k W ∧
      ∀ V, fails v V k i → own v j D < own v j V → own v k V ≤ own v k W := by
  obtain ⟨E,e⟩ := MannaTrack.result hs ij jk ki a f
  have ej := jHigh hs ij jk ki e.2.1 D g di
  obtain ⟨W,⟨fw,wj⟩,top⟩ := chooseMax
    (fun W => fails v W k i ∧ own v j D < own v j W) (own v k) ⟨E,e.2.2,ej⟩
  refine ⟨W,fw,wj,?_,fun V fv vj => top V ⟨fv,vj⟩⟩
  intro Y Z t V fv vi
  rcases lt_or_ge (own v i Y) (own v i D) with low|high
  · have zj := jHigh hs ij jk ki t.2.1 D g low
    exact (t.2.1.1.2 V fv vi).trans_le (top Z ⟨t.2.2,zj⟩)
  · exact (e.2.1.1.2 V fv (di.trans (high.trans_lt vi))).trans_le (top E ⟨e.2.2,ej⟩)

theorem quotaStep (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j) (b : maximal v j k i B)
    (g : fails v D j k) (di : own v i A < own v i D) (dj : own v j B ≤ own v j D)
    (high : ∀ X, fails v X j k → own v i A < own v i X → own v j X ≤ own v j D) :
    ∃ W, qual v k i j W ∧ own v j D < own v j W ∧ holds v j i k W ∧ quota v k W ∧
      ∀ V, fails v V k i → own v j D < own v j V → own v k V ≤ own v k W := by
  obtain ⟨W,fw,wj,h,top⟩ := bound hs ij jk ki a f g di
  have s (V : Assignment m) (fv : fails v V j i) (vj : own v j D ≤ own v j V) :
      own v k V ≤ own v k W := by
    by_contra! vk
    obtain ⟨P,p,pj,pk⟩ := reverse hs ij jk ki a f b fv (dj.trans vj)
      (fun R S t X u l => (h R S t X u l).trans vk)
    exact (vk.trans_le pk).not_ge (top P p (vj.trans_lt pj))
  refine ⟨W,⟨fw,?_⟩,wj,h,?_,top⟩
  · intro V fv vk
    by_contra! vj
    exact vk.not_ge (s V fv (wj.le.trans vj))
  have low (T : Assignment m) (ti : own v i A < own v i T)
      (tj : own v j D < own v j T) : own v k T ≤ own v k W := by
    by_contra! tk
    exact MannaDuo.exclude hs ij jk ki a f b (D := T)
      ⟨ti,dj.trans_lt tj,fun X u l => (high X u l).trans_lt tj,
        fun X u l => (top X u (tj.trans_le l)).trans_lt tk,
        fun R S t X u l => (h R S t X u l).trans tk⟩
  obtain ⟨T,tj,tk,ti,sum⟩ := MannaThird.parts v j k i jk ki ij D g
  obtain ⟨V,fv,vj,vk⟩ := MannaCrest.flip v D j k i jk ki ij g
  have l := s V fv vj.ge
  refine ⟨T,?_⟩
  intro z
  rcases MannaGuards.cover i j k z ij jk ki with hz|hz|hz <;> subst z
  · have eq : value v T k i = value v D k i := by
      linarith only [MannaGuarantee.total v k i j ki ij jk T,
        MannaGuarantee.total v k i j ki ij jk D,sum]
    exact eq.trans_le (vk.symm.trans_le l)
  · let Z := Equiv.swap j k ∘ T
    have zi : allocation_bundle Z i = allocation_bundle T i := by
      simpa only [Equiv.swap_apply_of_ne_of_ne ij ki.symm] using bundle_relabel (Equiv.swap j k) T i
    have zj : allocation_bundle Z j = allocation_bundle T k := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap j k) T k
    have zk : allocation_bundle Z k = allocation_bundle T j := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap j k) T j
    have r := low Z (by simpa only [own,value,zi] using di.trans_eq ti.symm)
      (by simpa only [own,value,zj] using tk)
    simpa only [own,value,zk] using r
  · exact low T (di.trans_eq ti.symm) tj

end MannaForward

open MannaBoundary MannaTrack MannaSweep MannaSplit MannaLink MixedManna

theorem mixed_manna_forward_quota (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A B : Fin m → Fin 3) (a : maximal v i j k A) (f : fails v A i j)
    (b : maximal v j k i B) (D : Fin m → Fin 3) (g : fails v D j k)
    (dj : own v j B ≤ own v j D) :
    value v D k i < own v k B ∧
    (own v i A < own v i D →
      ∃ W, qual v k i j W ∧ own v j D < own v j W ∧
        holds v j i k W ∧ quota v k W) := by
  constructor
  · obtain ⟨V,r,vj,vk⟩ := MannaCrest.flip v D j k i jk ki ij g
    by_contra! bad
    have h : holds v j i k V :=
      fun R S t X u l => (b.1.2.2 R S t X u l).trans_le (bad.trans_eq vk.symm)
    obtain ⟨W,w,wj,wk⟩ := MannaForward.reverse hs ij jk ki a f b r (dj.trans_eq vj.symm) h
    exact (b.1.1.2.1.2.1 W ((dj.trans_eq vj.symm).trans wj.le) w).not_ge
      ((bad.trans_eq vk.symm).trans wk)
  intro di
  obtain ⟨Y,⟨p,yi⟩,top⟩ := chooseMax
    (fun Y => fails v Y j k ∧ own v i A < own v i Y) (own v j) ⟨D,g,di⟩
  have y := top D ⟨g,di⟩
  obtain ⟨W,w,wj,h,q,_⟩ := MannaForward.quotaStep hs ij jk ki a f b p yi
    (dj.trans y) (fun X u l => top X ⟨u,l⟩)
  exact ⟨W,w,y.trans_lt wj,h,q⟩
