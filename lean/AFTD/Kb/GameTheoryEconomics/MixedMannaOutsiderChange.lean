import AFTD.Prelude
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
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_outsider_change

Topic: fair_division   Node: b2f2d6b02602

Provenance: helper lemma. IN-3398, OP-13, arXiv:1807.10684. A necessary condition in mixed_manna_stage_triangle after the obstruction to the two-gain test. Uses mixed_manna_no_reverse_stages and mixed_manna_opposite_violations.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Let A be a maximal ready stage for i failing toward j. Call an allocation a step when it strictly improves i and weakly improves k from A. Suppose a step D meets the incoming bound on j from all terminal k toward i records, and gives j strictly more than at every j toward k failure with i strictly above its value at A. There exists a Pareto efficient step Q maximizing j among steps, failing k toward i and changing the bundle of k from A. Moreover every Pareto efficient step P giving j at least as much as D and at least as much as every step obtained by updating the owner of one item of A must change the bundle of k.
-/

namespace MannaReroute
open Finset MixedManna MannaSplit MannaBoundary MannaTrack MannaSweep MannaLink
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A Q D : Assignment m}
set_option maxHeartbeats 1100000

def step (v : Profile m) (i k : Fin 3) (A D : Assignment m) :=
  own v i A < own v i D ∧ own v k A ≤ own v k D

lemma moves (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (q : step v i k A Q) (same : allocation_bundle A k = allocation_bundle Q k) :
    ∃ t, (A t = i ∧ Q t = j ∧ v i t < 0) ∨
         (A t = j ∧ Q t = i ∧ 0 < v i t) := by
  have separate (t : Fin m) : A t = k ↔ Q t = k := by
    simpa [allocation_bundle] using
      (show t ∈ allocation_bundle A k ↔ t ∈ allocation_bundle Q k by rw [same])
  by_contra! bad
  apply q.1.not_ge
  simp only [own,value,allocation_bundle,sum_filter]
  apply sum_le_sum
  intro t _
  rcases MannaGuards.cover i j k (A t) ij jk ki with ai|aj|ak
  · rcases MannaGuards.cover i j k (Q t) ij jk ki with qi|qj|qk
    · simp [ai,qi]
    · simp [ai,qj,ij.symm,(bad t).1 ai qj]
    · exact (ki (((separate t).mpr qk).symm.trans ai)).elim
  · by_cases qi : Q t = i
    · simp [qi,aj,ij.symm,(bad t).2 aj qi]
    · simp [qi,aj,ij.symm]
  · simp [ak,(separate t).mp ak,ki]

def bestMove (v : Profile m) (i j k : Fin 3) (A Q : Assignment m) : Prop :=
  ∀ (t : Fin m) (l : Fin 3), step v i k A (Function.update A t l) →
    own v j (Function.update A t l) ≤ own v j Q

lemma fixed (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (p : efficient v A) (f : fails v A i j)
    (q : step v i k A Q) (maxJ : bestMove v i j k A Q)
    (same : allocation_bundle A k = allocation_bundle Q k) :
    own v i A < value v Q i j := by
  by_contra! low
  have eq : value v A i k = value v Q i k := by simp only [value,same]
  have big : value v A i j ≤ own v i Q := by
    unfold own at low ⊢
    linarith only [low,eq,MannaGuarantee.total v i j k ij jk ki A,
      MannaGuarantee.total v i j k ij jk ki Q]
  obtain ⟨t,h⟩ := moves ij jk ki q same
  have gap := MannaPayer.eraseFail v A i j f t
  let X := Function.update A t (Q t)
  let Y := Function.update Q t (A t)
  have increase : step v i k A X ∧ own v i A < own v i Y ∧
      own v k A ≤ own v k Y ∧ own v j A + own v j Q = own v j X + own v j Y := by
    have qk := q.2
    rcases h with ⟨ai,qj,neg⟩|⟨aj,qi,pos⟩
    · simp [ai,ij] at gap
      simp only [step,X,Y,own,change_owner,mute_value,ai,qj,ite_true,if_neg ij,
        if_neg ij.symm,if_neg ki.symm,if_neg jk]
      unfold own at big qk
      refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [neg,big,gap,qk]
    · simp [aj,ij.symm] at gap
      simp only [step,X,Y,own,change_owner,mute_value,aj,qi,ite_true,if_neg ij,
        if_neg ij.symm,if_neg ki.symm,if_neg jk]
      unfold own at big qk
      refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [pos,big,gap,qk]
  obtain ⟨s,yi,yk,sum⟩ := increase
  have yj : own v j A ≤ own v j Y := by linarith only [sum,maxJ t (Q t) s]
  apply p
  refine ⟨Y,?_,i,yi⟩
  intro z
  rcases MannaGuards.cover i j k z ij jk ki with hz|hz|hz <;> subst z
  · exact yi.le
  · exact yj
  · exact yk

lemma noBack (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (p : efficient v A) (f : fails v A i j)
    (q : step v i k A Q) (maxJ : bestMove v i j k A Q)
    (same : allocation_bundle A k = allocation_bundle Q k) : ¬ fails v Q j i := by
  intro g
  have hi := fixed ij jk ki p f q maxJ same
  obtain ⟨t,h⟩ := moves ij jk ki q same
  have er := MannaPayer.eraseFail v Q j i g t
  have hj : own v j A < value v Q j i := by
    have sm : step v i k A (Function.update A t (Q t)) := by
      rcases h with ⟨ai,qj,neg⟩|⟨aj,qi,pos⟩
      · simp [step,own,change_owner,mute_value,ai,qj,ij.symm,ki.symm,jk]
        linarith only [neg]
      · simp [step,own,change_owner,mute_value,aj,qi,ij.symm,ki.symm,jk,pos]
    have z := maxJ t (Q t) sm
    unfold own at z ⊢
    rw [change_owner,mute_value] at z
    rcases h with ⟨ai,qj,_⟩|⟨aj,qi,_⟩
    · simp [ai,qj,ij,ij.symm] at z er
      linarith only [z,er]
    · simp [aj,qi,ij] at z er
      linarith only [z,er]
  let T := Equiv.swap i j ∘ Q
  have ti : allocation_bundle T i = allocation_bundle Q j := by
    simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i j) Q j
  have tj : allocation_bundle T j = allocation_bundle Q i := by
    simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i j) Q i
  have tk : allocation_bundle T k = allocation_bundle Q k := by
    simpa only [Equiv.swap_apply_of_ne_of_ne ki jk.symm] using bundle_relabel (Equiv.swap i j) Q k
  have rise : own v i A < own v i T := by simpa only [own,value,ti] using hi
  apply p
  refine ⟨T,?_,i,rise⟩
  intro z
  rcases MannaGuards.cover i j k z ij jk ki with hz|hz|hz <;> subst z
  · exact rise.le
  · simpa only [own,value,tj] using hj.le
  · simpa only [own,value,tk] using q.2

lemma incoming (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (_f : fails v A i j) (p : efficient v Q)
    (q : step v i k A Q) (back : ¬ fails v Q j i)
    (h : holds v i k j Q)
    (l : ∀ W, fails v W j k → own v i A < own v i W → own v j W < own v j Q) :
    fails v Q k i := by
  have r (W : Assignment m) (g : fails v W k j) (w : own v i A ≤ own v i W) :
      own v k W < own v k Q := (a.1.1.2.1.2.2 W w g).trans_le q.2
  by_contra ng
  obtain ⟨U,u⟩ := a.1.1.2.2.1
  apply q.1.not_ge (a.2 Q ?_)
  refine ⟨⟨p,⟨le_rfl,fun W t g => l W g (q.1.trans_le t),
    fun W t g => r W g (q.1.le.trans t)⟩,⟨U,fun d => (u d).trans q.1.le⟩,?_⟩,
    fun X E t V g w => (a.1.2.1 X E t V g w).trans_le q.2,h⟩
  intro x y g
  have xy : x ≠ y := by rintro rfl; exact lt_irrefl _ g.1
  rcases MannaGuards.cover i j k x ij jk ki with hr|hr|hr <;> subst x
  · rfl
  · rcases MannaGuards.cover i j k y ij jk ki with hr|hr|hr <;> subst y
    · exact (back g).elim
    · exact (xy rfl).elim
    · exact ((lt_irrefl _) (l Q g q.1)).elim
  · rcases MannaGuards.cover i j k y ij jk ki with hr|hr|hr <;> subst y
    · exact (ng g).elim
    · exact ((lt_irrefl _) (r Q g q.1.le)).elim
    · exact (xy rfl).elim

end MannaReroute

open MannaBoundary MannaSplit MannaTrack MixedManna MannaReroute

theorem mixed_manna_outsider_change (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A D : Fin m → Fin 3) (a : maximal v i j k A) (f : fails v A i j)
    (d : step v i k A D) (h : holds v i k j D)
    (l : ∀ W, fails v W j k → own v i A < own v i W → own v j W < own v j D) :
    (∃ Q, efficient v Q ∧ step v i k A Q ∧ fails v Q k i ∧
      (∀ T, step v i k A T → own v j T ≤ own v j Q) ∧
      allocation_bundle A k ≠ allocation_bundle Q k) ∧
    ∀ P, efficient v P → step v i k A P → own v j D ≤ own v j P →
      bestMove v i j k A P → allocation_bundle A k ≠ allocation_bundle P k := by
  obtain ⟨P,r,top⟩ := chooseMax (step v i k A) (own v j) ⟨D,d⟩
  obtain ⟨Q,p,w⟩ := improve v P
  have q : step v i k A Q := ⟨r.1.trans_le (w i),r.2.trans (w k)⟩
  have mJ (T : Assignment m) (t : step v i k A T) := (top T t).trans (w j)
  have no (T : Assignment m) (r : step v i k A T)
      (bm : bestMove v i j k A T) (g : fails v T k i) :
      allocation_bundle A k ≠ allocation_bundle T k := by
    intro eq
    have up := MannaReroute.fixed ij jk ki a.1.1.1 f r bm eq
    obtain ⟨V,t,tk,ti⟩ := MannaCrest.flip v T k i j ki ij jk g
    exact (a.1.1.2.1.2.2 V (up.le.trans_eq ti.symm) t).not_ge (r.2.trans_eq tk.symm)
  constructor
  · have back : ¬ fails v Q j i := by
      intro u
      obtain ⟨C,ci,cj,ck⟩ := MannaCycle.crossing v hs i j k ij jk ki A Q f u
      exact cj.not_ge (mJ C ⟨ci,(le_min le_rfl q.2).trans ck⟩)
    have g := MannaReroute.incoming ij jk ki a f p q back
      (fun X E t V u r => (h X E t V u r).trans_le (mJ D d))
      (fun W u r => (l W u r).trans_le (mJ D d))
    exact ⟨Q,p,q,g,mJ,no Q q (fun _ _ => mJ _) g⟩
  intro T pt t tj bt eq
  have g := MannaReroute.incoming ij jk ki a f pt t
    (noBack ij jk ki a.1.1.1 f t bt eq)
    (fun X E r V u e => (h X E r V u e).trans_le tj)
    (fun W u e => (l W u e).trans_le tj)
  exact no T t bt g eq
