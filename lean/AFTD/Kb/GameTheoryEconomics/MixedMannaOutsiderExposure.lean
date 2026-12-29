import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaIncomingSwitch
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
# mixed_manna_outsider_exposure

Topic: fair_division   Node: 4ca82669f7f9

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. A step in the maximal ready triangle argument for ef1_po_mixed_manna_three_agents, using mixed_manna_no_reverse_stages, mixed_manna_opposite_violations and mixed_manna_minimax_frontier.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Suppose no efficient EF1 allocation exists. Take a maximal ready stage A for i failing toward j. For every allocation D strictly raising i from A, assume both leaf utilities are strictly above their source utilities in every failure between j and k with i strictly above its level at A, and that j clears every readiness bound from terminal k to i records. Then some allocation W with failure k toward i gives j and k at least their own utilities at D. There is no efficiency or failure assumption on D.
-/

namespace MannaSwitch
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MannaLink MannaTrack MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C D E : Assignment m}
set_option maxHeartbeats 900000

def window (v : Profile m) (i j k : Fin 3) (A D : Assignment m) : Prop :=
  region v i j k A D ∧ holds v i k j D ∧
    ∀ W, fails v W j k → own v i A < own v i W → own v j W < own v j D

lemma inheritBound (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j) (r : region v i j k A D) :
    holds v i j k D := by
  intro X Y t W g u
  exact (t.2.1.1.2 W g u).trans (r.2 Y t.2.2 (reverseStep hs ij jk ki a.1.2.1 f t))

lemma back (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j)
    (p : efficient v D) (w : window v i j k A D) (nf : ¬ fails v D k i) :
    fails v D j i := by
  obtain ⟨Y,q⟩ := a.1.1.2.2.1
  by_contra ng
  apply w.1.1.not_ge (a.2 D ?_)
  refine ⟨⟨p,⟨le_rfl,fun W t g => w.2.2 W g (w.1.1.trans_le t),
    fun W t g => w.1.2 W g (w.1.1.trans_le t)⟩,⟨Y,fun l => (q l).trans w.1.1.le⟩,?_⟩,
    inheritBound hs ij jk ki a f w.1,w.2.1⟩
  intro x y g
  have xy : x ≠ y := by rintro rfl; exact lt_irrefl _ g.1
  rcases MannaGuards.cover i j k x ij jk ki with hr|hr|hr <;> subst x
  · rfl
  · rcases MannaGuards.cover i j k y ij jk ki with hr|hr|hr <;> subst y
    · exact (ng g).elim
    · exact (xy rfl).elim
    · exact ((lt_irrefl _) (w.2.2 D g w.1.1)).elim
  · rcases MannaGuards.cover i j k y ij jk ki with hr|hr|hr <;> subst y
    · exact (nf g).elim
    · exact ((lt_irrefl _) (w.1.2 D g w.1.1)).elim
    · exact (xy rfl).elim

end MannaSwitch

open MannaSwitch MannaLink MannaGuarantee MannaBoundary MannaSplit MannaSweep MannaTrack MixedManna

theorem mixed_manna_outsider_exposure (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A D : Fin m → Fin 3) (a : maximal v i j k A) (f : fails v A i j)
    (d : MannaSwitch.window v i j k A D)
    (hn : ¬ ∃ P, fair v P ∧ efficient v P) :
    ∃ W, fails v W k i ∧ own v j D ≤ own v j W ∧ own v k D ≤ own v k W := by
  obtain ⟨E,e⟩ := MannaTrack.result hs ij jk ki a f
  by_contra! h
  obtain ⟨P,p,u⟩ := improve v D
  have w : MannaSwitch.window v i j k A P :=
    ⟨⟨d.1.1.trans_le (u i),fun W g l => (d.1.2 W g l).trans_le (u k)⟩,
      fun X Y t W g l => (d.2.1 X Y t W g l).trans_le (u j),
      fun W g l => (d.2.2 W g l).trans_le (u j)⟩
  have g := MannaSwitch.back hs ij jk ki a f p w
    (fun r => (h P r (u j)).not_ge (u k))
  have q : qual v j i k P :=
    ⟨g,fun T t l => (h T t ((u j).trans l.le)).trans_le (u k)⟩
  have high (W) (r : fails v W j i)
      (t : ∀ X, fails v X k j → own v i A < own v i X → own v k X < own v k W) :
      own v j W < own v j E := by
    obtain ⟨U,ui,uj,uk⟩ := MannaCycle.crossing v hs i j k ij jk ki A W f r
    exact uj.trans_le (e.2.1.2.2 U ⟨ui,fun X s l =>
      (lt_min (e.1.2 X s l) (t X s l)).trans_le uk⟩).1
  have b : qual v k i j E := ⟨e.2.2,fun W g l =>
    high W g (fun X s t => (e.2.1.1.2 X s t).trans l)⟩
  exact hn (mixed_manna_incoming_switch m v hs i j k ij jk ki P E q b
    (high P g w.1.2) w.2.1 (MannaSwitch.inheritBound hs ij jk ki a f e.2.1.1))
