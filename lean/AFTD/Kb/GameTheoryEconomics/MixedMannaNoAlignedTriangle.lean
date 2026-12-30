import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaAlignedCycle
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoJointRise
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
# mixed_manna_no_aligned_triangle

Topic: fair_division   Node: 7fea630484b9

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. Internal step in the analysis of tied levels for mixed_manna_stage_triangle. See state/campaigns/ef1_po_mixed_manna_three_agents/in3423.md.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Consider three allocations A, B and C failing EF1 respectively from i to j, j to k and k to i. Let q be the three source utilities. Assume the i bundle at A and B is the same, the j bundle at B and C is the same and the k bundle at C and A is the same. In each cyclic order, assume also that any failure i toward j with k getting strictly more than q(k) gives i strictly less than q(i). Then A, B, C cannot all be maximal ready stages for their sources.
-/

namespace MannaEqual
open Finset MannaBoundary MannaSplit MannaTrack MannaSweep MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C D : Assignment m} {q : Fin 3 → ℝ}
set_option maxHeartbeats 1000000

def below (v : Profile m) (q : Fin 3 → ℝ) (i j k : Fin 3) :=
  ∀ W, fails v W i j → q k < own v k W → own v i W < q i

lemma block (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (b : maximal v j k i B)
    (h : aligned v q i j k A B C) (l : below v q j k i) (r : below v q k i j)
    (di : q i < own v i D) (dj : q j < own v j D) (dk : q k ≤ own v k D) : False := by
  obtain ⟨f,g,_,u,w,y,e,_,t⟩ := h
  apply MannaDuo.exclude hs ij jk ki a f b (D := D)
  refine ⟨u.trans_lt di,w.trans_lt dj,?_,?_,?_⟩
  · exact fun X fx s => (l X fx (u.symm.trans_lt s)).trans dj
  · exact fun X fx s => (r X fx (dj.trans_le s)).trans_le dk
  intro X Z z W fw h
  by_cases p : own v i X < q i
  · have ib : own v i B = q i := by simpa only [own,value,e] using u
    have zj := jHigh hs ij jk ki z.2.1 B g (p.trans_eq ib.symm)
    exact (z.2.1.1.2 W fw h).trans ((r Z z.2.2 (w.symm.trans_lt zj)).trans_le dk)
  have ak : own v k A = q k := by simpa only [own,value,t] using y
  exact (a.1.1.2.1.2.2 W (u.le.trans ((le_of_not_gt p).trans h.le)) fw).trans_le
    (ak.le.trans dk)

lemma choose {D : Assignment m} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x y : Fin 3) (xy : x ≠ y) (a : q x < own v x D) (b : q y < own v y D) :
    (q i < own v i D ∧ q j < own v j D) ∨ (q j < own v j D ∧ q k < own v k D) ∨
      (q k < own v k D ∧ q i < own v i D) := by
  rcases MannaGuards.cover i j k x ij jk ki with p|p|p <;>
    rcases MannaGuards.cover i j k y ij jk ki with t|t|t <;> subst x y <;> tauto

end MannaEqual
open MannaEqual MannaTrack

theorem mixed_manna_no_aligned_triangle (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (q : Fin 3 → ℝ)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A B C : Fin m → Fin 3) (h : MannaEqual.aligned v q i j k A B C)
    (x : below v q i j k) (y : below v q j k i) (z : below v q k i j) :
    ¬ (maximal v i j k A ∧ maximal v j k i B ∧ maximal v k i j C) := by
  rintro ⟨a,b,c⟩
  obtain ⟨D,l,u,w,n,d,e⟩ := mixed_manna_aligned_cycle m v q i j k ij jk ki A B C h
  rcases MannaEqual.choose ij jk ki u w n d e with p|p|p
  · exact MannaEqual.block hs ij jk ki a b h y z p.1 p.2 (l k)
  · exact MannaEqual.block hs jk ki ij b c (turn h) z x p.1 p.2 (l i)
  · exact MannaEqual.block hs ki ij jk c a (turn (turn h)) x y p.1 p.2 (l j)
