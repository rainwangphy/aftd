import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeEdge
import AFTD.Kb.GameTheoryEconomics.MixedMannaNoJointRise
import AFTD.Kb.GameTheoryEconomics.MixedMannaTwoQuotaFailures
import AFTD.Kb.GameTheoryEconomics.MixedMannaCutPartition
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfForwardCuts
import AFTD.Kb.GameTheoryEconomics.MixedMannaProtectedPair
import AFTD.Kb.GameTheoryEconomics.MixedMannaOutsiderExposure
import AFTD.Kb.GameTheoryEconomics.MixedMannaIncomingSwitch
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
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_edge_overshoot

Topic: fair_division   Node: dd7df2102d06

Provenance: helper lemma. IN-3546, OP-13, arXiv:1807.10684, Theorem 2. Structural step toward mixed_manna_stage_triangle. See state/campaigns/manna3546/NOTES.md.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Assume maximal ready stages A for i and C for k, with a failure from k to i at C. Take the threshold b and assignment P satisfying all the conditions of MannaBank.Bank, as obtained from mixed_manna_opposite_edge. If k gets strictly more at P than at C, some failure from i to j gives i and k at least their respective utilities at P. Every failure from j to i giving k at least as much as P gives j strictly less than b, and a failure from j to k with i strictly above its utility at A attains b for j. Conversely if a j to i failure gives j at least b and k strictly more than P, then k gets at most at P what it gets at C, every failure from i to j with k strictly above P gives i strictly less than A, and A clears the i bound imposed by every terminal j to k record.
-/

namespace MannaBank
open MannaBoundary MannaSplit MannaTrack MannaSweep MannaLink MannaSwitch MannaGuarantee MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C D E P W : Assignment m} {b : ℝ}
set_option maxHeartbeats 1100000

lemma cannot (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (c : maximal v k i j C) (g : fails v C k i)
    (q : Bank v i j k A b P) (high : own v k C < own v k P)
    (d : admissible v i j k A b D) (w : own v k P ≤ own v k D)
    (l : clears v k i j (own v k P) D) (r : clears v k j i (own v k P) D) : False := by
  obtain ⟨R,p,u⟩ := improve v D
  have ri := d.1.trans_le (u i)
  have rj := d.2.trans_le (u j)
  have rk := w.trans (u k)
  have h := high.trans_le rk
  obtain ⟨Y,y⟩ := a.1.1.2.2.1
  obtain ⟨Z,z⟩ := c.1.1.2.2.1
  have leaf : live v i k j (own v i R) R :=
    ⟨le_rfl,fun T t f => (q.high T f (ri.trans_le t)).trans_le rk,
      fun T t f => (q.bound.2.1 T (Or.inl ⟨f,ri.trans_le t⟩)).trans_lt rj⟩
  have leaf' : live v k i j (own v k R) R :=
    ⟨le_rfl,fun T t f => (l T (rk.trans t) f).trans_le (u i),
      fun T t f => (r T (rk.trans t) f).trans_le (u j)⟩
  have bound := clearsH q.bound rj
  obtain ⟨F,t⟩ := MannaTrack.result hs ki ij jk c g
  have hold : holds v k i j R := by
    intro L E e W f l
    have b' := reverseStep hs ki ij jk c.1.2.1 g e
    exact (e.2.1.1.2 W f l).trans (bound C F t E e.2.2 b')
  rcases MannaDuo.eitherReady hs ki ij jk p
      ⟨Z,fun o => (z o).trans h.le⟩ ⟨Y,fun o => (y o).trans ri.le⟩
      leaf' leaf hold bound with s|s
  · exact h.not_ge (c.2 R s)
  exact ri.not_ge (a.2 R s.swap)

lemma excess (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (c : maximal v k i j C) (g : fails v C k i)
    (q : Bank v i j k A b P) (high : own v k C < own v k P) :
    (∃ W, fails v W i j ∧ own v k P ≤ own v k W ∧ own v i P ≤ own v i W) ∧
    (∀ W, fails v W j i → own v k P ≤ own v k W → own v j W < b) ∧
    (∃ W, fails v W j k ∧ own v i A < own v i W ∧ own v j W = b) := by
  have notlow : ¬ clears v k i j (own v k P) P := by
    intro l
    exact cannot hs ij jk ki a c g q high q.right le_rfl l (fun W h f => q.closed f h)
  unfold clears at notlow
  push Not at notlow
  obtain ⟨U,u,f,y⟩ := notlow
  obtain ⟨X,⟨x,fx⟩,top⟩ := chooseMax
    (fun X => own v k P ≤ own v k X ∧ fails v X i j) (own v i) ⟨U,u,f⟩
  have xi := q.right.1.trans_le (y.trans (top U ⟨u,f⟩))
  have small (W) (fw : fails v W j i) (w : own v k P ≤ own v k W) : own v j W < b := by
    by_contra! bw
    obtain ⟨Y,⟨yk,fy⟩,best⟩ := chooseMax
      (fun Y => own v k P ≤ own v k Y ∧ fails v Y j i) (own v j) ⟨W,w,fw⟩
    obtain ⟨R,ri,rj,rk⟩ := MannaCycle.crossing v hs i j k ij jk ki X Y fx fy
    exact cannot hs ij jk ki a c g q high
      ⟨xi.trans ri,(bw.trans (best W ⟨w,fw⟩)).trans_lt rj⟩ ((le_min x yk).trans rk)
      (fun T t h => (top T ⟨t,h⟩).trans_lt ri) (fun T t h => (best T ⟨t,h⟩).trans_lt rj)
  refine ⟨⟨U,f,u,y⟩,small,?_⟩
  rcases q.witness with e|⟨W,w,⟨l,d⟩|⟨l,d⟩⟩
  · obtain ⟨R,ri,rk⟩ := MannaBoundary.raise_own v X i j k ki.symm jk fx
    exact (cannot hs ij jk ki a c g q high (D:=R)
      ⟨xi.trans ri,e.trans_lt (MannaRays.lo v j R)⟩ (x.trans_eq rk)
      (fun T t h => (top T ⟨t,h⟩).trans_lt ri)
      (fun T t h => (small T h t).trans (e.trans_lt (MannaRays.lo v j R)))).elim
  · exact ⟨W,l,d,w⟩
  · exact ((small W l d.le).ne w).elim

lemma lowAtReverse (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (q : Bank v i j k A b P) (g : fails v W j i)
    (w : own v k P < own v k W) (l : b ≤ own v j W) :
    (∀ X, fails v X i j → own v k P < own v k X → own v i X < own v i A) ∧
      holds v k j i A := by
  have bound (X) (f : fails v X i j) (h : own v k P < own v k X) :
      own v i X < own v i A := by
    by_contra! hx
    obtain ⟨R,ri,rj,rk⟩ := MannaCycle.crossing v hs i j k ij jk ki X W f g
    exact ((lt_min h w).trans_le rk).not_ge (q.best R ⟨hx.trans_lt ri,l.trans_lt rj⟩).1
  refine ⟨bound,?_⟩
  intro B F t X f z
  rcases lt_or_ge (own v j B) b with s|s
  · have fk := jHigh hs jk ki ij t.2.1 P q.bad (s.trans q.right.2)
    exact (t.2.1.1.2 X f z).trans (bound F t.2.2 fk)
  by_contra! h
  obtain ⟨R,ri,rk,rj⟩ := MannaCycle.crossing v hs i k j ki.symm jk.symm ij.symm X P f q.bad
  exact rk.not_ge (q.best R ⟨h.trans_lt ri,(lt_min (s.trans_lt z) q.right.2).trans_le rj⟩).1

end MannaBank
open MannaBoundary MannaSplit MannaTrack MannaBank MixedManna

theorem mixed_manna_edge_overshoot (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A C P : Fin m → Fin 3) (b : ℝ) (a : maximal v i j k A)
    (c : maximal v k i j C) (g : fails v C k i)
    (q : Bank v i j k A b P) :
    (own v k C < own v k P →
      (∃ W, fails v W i j ∧ own v k P ≤ own v k W ∧ own v i P ≤ own v i W) ∧
      (∀ W, fails v W j i → own v k P ≤ own v k W → own v j W < b) ∧
      (∃ W, fails v W j k ∧ own v i A < own v i W ∧ own v j W = b)) ∧
    (∀ W, fails v W j i → own v k P < own v k W → b ≤ own v j W →
      own v k P ≤ own v k C ∧
      (∀ X, fails v X i j → own v k P < own v k X → own v i X < own v i A) ∧
      holds v k j i A) := by
  have h := excess hs ij jk ki a c g q
  exact ⟨h,fun W f w l => ⟨le_of_not_gt fun t => (h t).2.1 W f w.le |>.not_ge l,
    lowAtReverse hs ij jk ki q f w l⟩⟩
