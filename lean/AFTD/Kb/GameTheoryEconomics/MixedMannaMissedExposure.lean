import AFTD.Prelude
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
# mixed_manna_missed_exposure

Topic: fair_division   Node: 22458c8a2393

Provenance: helper lemma. IN-3505. OP-13, arXiv:1807.10684, Theorem 2 for two agents. See state/campaigns/manna3505/NOTES.md. Step toward mixed_manna_stage_triangle using mixed_manna_outsider_exposure. Removes the nonexistence assumption for the indicated three sufficient conditions on an exposed point.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Fix distinct i,j,k in this order. Suppose a maximal ready stage A for i fails toward j and a maximal ready stage C for k fails toward i. Take an assignment D strictly improving i over A. Assume each of j,k strictly beats its own utility in every assignment where it fails toward the other and i strictly beats its own utility at A. Also assume j at D beats every readiness bound from terminal k toward i records. Suppose there is no assignment failing k toward i that weakly matches or exceeds both j and k utilities at D. Then i at A strictly clears every readiness bound from terminal j toward k records. Moreover k at D is strictly below k at C and strictly above k at every assignment failing i toward j with i at least at its level in A. The result allows an efficient EF1 allocation elsewhere.
-/

namespace MannaMiss
open MannaBoundary MannaSplit MannaLink MannaTrack MannaGuarantee MannaSweep MannaSwitch MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A C D P : Assignment m}
set_option maxHeartbeats 1000000

def miss (v : Profile m) (i j k : Fin 3) (A D : Assignment m) :=
  MannaSwitch.window v i j k A D ∧
    ∀ W, fails v W k i → own v j D ≤ own v j W → own v k W < own v k D

lemma enlarge (d : miss v i j k A D) (pi : own v i A < own v i P)
    (pj : own v j D ≤ own v j P) (pk : own v k D ≤ own v k P) :
    miss v i j k A P :=
  ⟨⟨⟨pi,fun W g l => (d.1.1.2 W g l).trans_le pk⟩,
    fun X Y t W g l => (d.1.2.1 X Y t W g l).trans_le pj,
    fun W g l => (d.1.2.2 W g l).trans_le pj⟩,
    fun W g l => (d.2 W g (pj.trans l)).trans_le pk⟩

lemma must (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j)
    (p : efficient v P) (d : miss v i j k A P) : fails v P j i :=
  MannaSwitch.back hs ij jk ki a f p d.1 (fun r => (lt_irrefl _) (d.2 P r le_rfl))

lemma between (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j)
    (c : maximal v k i j C) (g : fails v C k i)
    (d : miss v i j k A D) :
    own v k D < own v k C ∧
    ∀ W, fails v W i j → own v i A ≤ own v i W → own v k W < own v k D := by
  obtain ⟨X,⟨xi,xk⟩,top⟩ := chooseMax
    (fun X => own v i A < own v i X ∧ own v k D ≤ own v k X)
    (own v j) ⟨D,d.1.1.1,le_rfl⟩
  obtain ⟨Q,e,u⟩ := improve v X
  have q := enlarge d (xi.trans_le (u i)) ((top D ⟨d.1.1.1,le_rfl⟩).trans (u j)) (xk.trans (u k))
  have r := must hs ij jk ki a f e q
  constructor
  · by_contra! low
    have h := low.trans (xk.trans (u k))
    obtain ⟨E,t⟩ := MannaTrack.result hs ki ij jk c g
    rcases h.eq_or_lt with l|l
    · exact ((q.2 C g (c.1.1.2.1.2.2 Q h r).le).ne l)
    · exact (lt_irrefl _) (q.1.2.1 C E t Q r l)
  intro W w wi
  by_contra! wk
  obtain ⟨Y,yi,yj,yk⟩ := MannaCycle.crossing v hs i j k ij jk ki W Q w r
  exact yj.not_ge ((top Y ⟨wi.trans_lt yi,(le_min wk (xk.trans (u k))).trans yk⟩).trans (u j))

lemma bound (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j)
    (d : miss v i j k A D) : holds v k j i A := by
  obtain ⟨X,x,maxX⟩ := chooseMax (miss v i j k A) (own v j) ⟨D,d⟩
  obtain ⟨Q,p,u⟩ := improve v X
  have q := enlarge x (x.1.1.1.trans_le (u i)) (u j) (u k)
  have r := must hs ij jk ki a f p q
  obtain ⟨E,e⟩ := MannaTrack.result hs ij jk ki a f
  obtain ⟨R,ri,rj,rk⟩ := MannaCycle.crossing v hs i j k ij jk ki A Q f r
  have ej := rj.trans_le (e.2.1.2.2 R ⟨ri,fun W g l =>
    (lt_min (e.1.2 W g l) (q.1.1.2 W g l)).trans_le rk⟩).1
  obtain ⟨Z,⟨z,zj⟩,top⟩ := chooseMax
    (fun Z => fails v Z k i ∧ own v j Q < own v j Z) (own v k) ⟨E,e.2.2,ej⟩
  have stop (Y : Assignment m) (yi : own v i A < own v i Y)
      (yj : own v j Q < own v j Y) (yk : own v k Z < own v k Y) : False := by
    have ny : miss v i j k A Y :=
      ⟨⟨⟨yi,fun W g l => (e.2.1.1.2 W g l).trans ((top E ⟨e.2.2,ej⟩).trans_lt yk)⟩,
        fun B F t W g l => (q.1.2.1 B F t W g l).trans yj,
        fun W g l => (q.1.2.2 W g l).trans yj⟩,
        fun W g l => (top W ⟨g,yj.trans_le l⟩).trans_lt yk⟩
    exact yj.not_ge ((maxX Y ny).trans (u j))
  intro B F t W g wj
  by_contra! wi
  rcases lt_or_ge (own v j B) (own v j Q) with b|b
  · have fk := jHigh hs jk ki ij t.2.1 Z z (b.trans zj)
    obtain ⟨Y,yi,yj,yk⟩ := MannaCycle.crossing v hs i j k ij jk ki F Q t.2.2 r
    exact stop Y (wi.trans_lt ((t.2.1.1.2 W g wj).trans yi)) yj
      ((lt_min fk (q.2 Z z zj.le)).trans_le yk)
  · obtain ⟨Y,yi,yk,yj⟩ := MannaCycle.crossing v hs i k j ki.symm jk.symm ij.symm W Z g z
    exact stop Y (wi.trans_lt yi) ((lt_min (b.trans_lt wj) zj).trans_le yj) yk

end MannaMiss
open MannaBoundary MannaSplit MannaTrack MannaSwitch MixedManna

theorem mixed_manna_missed_exposure (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A C D : Fin m → Fin 3) (a : maximal v i j k A) (f : fails v A i j)
    (c : maximal v k i j C) (g : fails v C k i)
    (d : MannaSwitch.window v i j k A D)
    (no : ¬ ∃ W, fails v W k i ∧ own v j D ≤ own v j W ∧ own v k D ≤ own v k W) :
    holds v k j i A ∧ own v k D < own v k C ∧
      ∀ W, fails v W i j → own v i A ≤ own v i W → own v k W < own v k D := by
  have miss : MannaMiss.miss v i j k A D :=
    ⟨d,fun W r u => lt_of_not_ge fun h => no ⟨W,r,u,h⟩⟩
  exact ⟨MannaMiss.bound hs ij jk ki a f miss,MannaMiss.between hs ij jk ki a f c g miss⟩
