import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfForwardCuts
import AFTD.Kb.GameTheoryEconomics.MixedMannaIncomingSwitch
import AFTD.Kb.GameTheoryEconomics.MixedMannaProtectedPair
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
# mixed_manna_cut_partition

Topic: fair_division   Node: af8914c41645

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. Necessary conditions for a counterexample to ef1_po_mixed_manna_three_agents via ef1_po_mixed_manna_three_of_forward_cuts. See state/campaigns/ef1_po_mixed_manna_three_agents/in3423.md.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Assume a maximal ready triangle of failures i toward j, j toward k and k toward i but no efficient EF1 assignment. Let H(j) denote the j bound imposed by terminal k toward i records, and rotate for other roles. Take a failure i toward j at D above H(i) with k strictly above c. Let b,c weakly bound H(j),H(k). Require J at most b at every failure j toward k with I above I(D), and K at most c at every k toward i failure with J above b. Then some partition has all three values at most b for j, its first two parts both strictly beat I(D) for i and its third strictly beats c for k. In particular b reaches the minimax share for j.
-/

namespace MannaCascade
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MannaLink MannaTrack MannaShield MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C D E P : Assignment m}
set_option maxHeartbeats 1400000


variable {W : Assignment m} {a b c : ℝ}

def base (v : Profile m) (i j k : Fin 3) (b : ℝ) :=
  ∀ A E, terminal v k i j A E → ∀ X, fails v X j i → own v k A < own v k X → own v j X ≤ b

def cap (v : Profile m) (i j k : Fin 3) (c a : ℝ) :=
  ∀ X, fails v X i j → c < own v k X → own v i X ≤ a

lemma ban (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (a : maximal v i j k A) (f : fails v A i j)
    (q : qual v j i k W) (s : holds v i k j W) (t : holds v j i k W) : False := by
  obtain ⟨E,e⟩ := MannaTrack.result hs ij jk ki a f
  obtain ⟨R,ri,rj,rk⟩ := MannaCycle.crossing v hs i j k ij jk ki A W f q.1
  have r : region v i j k A R := ⟨ri,fun X x l =>
    (lt_min (e.1.2 X x l) (t A E e X x l)).trans_le rk⟩
  have b : qual v k i j E := ⟨e.2.2,fun X x l => above hs ij jk ki e.1 e.2.1 X x l.le⟩
  exact hn (mixed_manna_incoming_switch m v hs i j k ij jk ki W E q b
    (rj.trans_le (e.2.1.2.2 R r).1)
    s
    (reverseHold hs ij jk ki a.1.2.1 f e.2.1))

lemma block (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hn : ¬ ∃ W, fair v W ∧ efficient v W) (tri : triangle v i j k)
    (s : holds v k j i W) (t : base v i j k b) (u : base v j k i c)
    (g : cap v j k i (own v i W) b) (h : cap v k i j b c)
    (p : cap v i j k c (own v i W))
    (di : own v i W < own v i D) (dj : b < own v j D) (dk : c < own v k D) : False := by
  refine hn (MannaTurn.solve hs ij jk ki tri ⟨D,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩)
  · exact fun X Y z P f l => (t X Y z P f l).trans_lt dj
  · exact fun P l f => (h P f (dj.trans_le l)).trans_lt dk
  · exact fun X Y z P f l => (u X Y z P f l).trans_lt dk
  · exact fun P l f => (p P f (dk.trans_le l)).trans_lt di
  · exact fun X Y z P f l => (s X Y z P f l).trans di
  · exact fun P l f => (g P f (di.trans_le l)).trans_lt dj

def tight (v : Profile m) (i j k : Fin 3) (D : Assignment m) (b c : ℝ) :=
  fails v D i j ∧ holds v k j i D ∧ c < own v k D ∧
    base v i j k b ∧ base v j k i c ∧ cap v j k i (own v i D) b ∧ cap v k i j b c

lemma divide (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hn : ¬ ∃ W, fair v W ∧ efficient v W) (tri : triangle v i j k)
    (r : tight v i j k W b c) (p : cap v i j k c (own v i W)) :
    ∃ T, (∀ l, value v T j l ≤ b) ∧ own v i W < value v T i i ∧
      own v i W < value v T i j ∧ own v k T = own v k W := by
  obtain ⟨f,s,w,t,u,g,h⟩ := r
  obtain ⟨T,ti,tj,tk,eq⟩ := MannaThird.parts v i j k ij jk ki W f
  refine ⟨T,?_,ti,tj,tk⟩
  intro l
  rcases MannaGuards.cover i j k l ij jk ki with z|z|z <;> subst l
  · let P := Equiv.swap i j ∘ T
    have pi : allocation_bundle P i = allocation_bundle T j := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i j) T j
    have pj : allocation_bundle P j = allocation_bundle T i := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i j) T i
    have pk : allocation_bundle P k = allocation_bundle T k := by
      simpa only [Equiv.swap_apply_of_ne_of_ne ki jk.symm] using bundle_relabel (Equiv.swap i j) T k
    by_contra! high
    apply block hs ij jk ki hn tri s t u g h p (D:=P)
    · simpa only [own,value,pi] using tj
    · simpa only [own,value,pj] using high
    · simpa only [own,value,pk] using w.trans_eq tk.symm
  · exact le_of_not_gt fun d => block hs ij jk ki hn tri s t u g h p
      (D:=T) ti d (w.trans_eq tk.symm)
  · obtain ⟨P,z,x,y⟩ := MannaCrest.flip v W i j k ij jk ki f
    by_contra! high
    have pj : b < own v j P := by
      rw [y]
      linarith only [MannaGuarantee.total v j i k ij.symm ki.symm jk.symm T,
        MannaGuarantee.total v j i k ij.symm ki.symm jk.symm W,eq,high]
    obtain ⟨A,B,C,_,_,_,_,d,e⟩ := tri
    exact ban hs ki ij jk hn d e (W:=P)
      ⟨z,fun X bad v => (g X bad (x.symm.trans_lt v)).trans_lt pj⟩
      (fun X Y r V m n => (s X Y r V m n).trans_eq x.symm)
      (fun X Y r V m n => (t X Y r V m n).trans_lt pj)

end MannaCascade

open MannaBoundary MannaSplit MannaTrack MannaCascade MixedManna

theorem mixed_manna_cut_partition (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (tri : triangle v i j k) (D : Fin m → Fin 3) (b c : ℝ)
    (r : tight v i j k D b c) :
    ∃ T, (∀ l, value v T j l ≤ b) ∧ own v i D < value v T i i ∧
      own v i D < value v T i j ∧ c < own v k T := by
  obtain ⟨f,s,w,t,u,g,h⟩ := r
  obtain ⟨W,⟨z,y⟩,p⟩ := chooseMax (fun W => fails v W i j ∧ c < own v k W)
    (own v i) ⟨D,f,w⟩
  have x := p D ⟨f,w⟩
  have q : tight v i j k W b c :=
    ⟨z,fun X Y a V l n => (s X Y a V l n).trans_le x,y,t,u,
      fun P l n => g P l (x.trans_lt n),h⟩
  obtain ⟨T,bj,ti,tj,tk⟩ := divide hs ij jk ki hn tri q (fun P l n => p P ⟨l,n⟩)
  exact ⟨T,bj,x.trans_lt ti,x.trans_lt tj,y.trans_eq tk.symm⟩
