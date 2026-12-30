import AFTD.Prelude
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
# mixed_manna_raise_floor

Topic: fair_division   Node: 3cb967c4ce80

Provenance: helper lemma. IN-3505, OP-13, arXiv:1807.10684. A step toward mixed_manna_stage_triangle. Uses the strict endpoints of mixed_manna_no_reverse_stages and the edge of mixed_manna_minimax_frontier. See state/campaigns/manna3505/NOTES.md.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. For the following definitions take distinct agents a,b,c. A stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. Fix distinct agents i,j,k and a real threshold t at least the minimax share of i. Suppose a complete allocation D gives i utility at least t. In each of the two orders (j,k) require the following two conditions. Every allocation with a failure from j toward k and i utility at least t gives j strictly lower utility than at D. For every allocation W with a failure from j toward i and j utility at least its utility at D, there exists a complete allocation Y in which i has utility at least t, j has strictly higher utility than at W and k has at least its utility at W. This last condition also tests W with i utility below t. Then there exists a ready stage B for i with utility at least t for i and utilities for j and k each at least their respective utilities at D. Values may have arbitrary signs.
-/

namespace MannaRaise
open MannaBoundary MannaSplit MannaLink MannaTrack MannaGuarantee MannaSweep MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B D : Assignment m} {t : ℝ}
set_option maxHeartbeats 1000000

def liftable (v : Profile m) (i j k : Fin 3) (t : ℝ) (D : Assignment m) :=
  ∀ W, fails v W j i → own v j D ≤ own v j W →
    ∃ Y, t ≤ own v i Y ∧ own v j W < own v j Y ∧ own v k W ≤ own v k Y

lemma protect (cl : clears v i j k t D) (l : liftable v i j k t D)
    (bd : own v j D ≤ own v j B) : holds v i k j B := by
  intro X E h W f hi
  by_contra! hj
  obtain ⟨Z,⟨g,u⟩,top⟩ := chooseMax
    (fun Z => fails v Z j i ∧ own v k X < own v k Z) (own v j) ⟨W,f,hi⟩
  have z := (bd.trans hj).trans (top W ⟨f,hi⟩)
  obtain ⟨Y,y,up,w⟩ := l Z g z
  have r : region v k i j X Y :=
    ⟨u.trans_le w,fun T a b => (top T ⟨a,b⟩).trans_lt up⟩
  have e := y.trans (h.2.1.2.2 Y r).1
  exact (cl E e h.2.2).not_ge (z.trans (h.2.1.1.2 Z g u).le)

lemma incoming (b : edge v i j k t B) (l : liftable v i j k t D)
    (bd : own v j D ≤ own v j B) : ¬ fails v B j i := by
  intro g
  obtain ⟨Y,y,p,q⟩ := l B g bd
  exact p.not_ge (b.2.2 Y y p.le q).1

end MannaRaise
open MannaBoundary MannaSplit MannaLink MannaTrack MannaGuarantee MannaSweep MannaRaise MixedManna

theorem mixed_manna_raise_floor (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (t : ℝ) (D : Fin m → Fin 3) (q : ∃ W, ∀ a, value v W i a ≤ t)
    (d : live v i j k t D) (l : liftable v i j k t D) (r : liftable v i k j t D) :
    ∃ B, ready v i j k B ∧ t ≤ own v i B ∧ own v j D ≤ own v j B ∧ own v k D ≤ own v k B := by
  obtain ⟨A,⟨ai,aj,ak⟩,best⟩ := chooseMax
    (fun A => t ≤ own v i A ∧ own v j D ≤ own v j A ∧ own v k D ≤ own v k A)
    (fun A => own v j A + own v k A) ⟨D,d.1,le_rfl,le_rfl⟩
  obtain ⟨B,p,u⟩ := improve v A
  have bi := ai.trans (u i)
  have bj := aj.trans (u j)
  have bk := ak.trans (u k)
  have b := d.up B bi bj bk
  have e : edge v i j k t B := by
    refine ⟨b,p,?_⟩
    intro Y y h g
    have a := (best Y ⟨y,bj.trans h,bk.trans g⟩).trans (add_le_add (u j) (u k))
    constructor <;> linarith only [a,h,g]
  obtain ⟨W,w⟩ := q
  refine ⟨B,⟨⟨p,⟨le_rfl,fun Y y f => b.2.1 Y (bi.trans y) f,fun Y y f => b.2.2 Y (bi.trans y) f⟩,⟨W,fun a => (w a).trans bi⟩,?_⟩,
    MannaRaise.protect d.2.2 r bk,MannaRaise.protect d.2.1 l bj⟩,bi,bj,bk⟩
  intro x y f
  have xy : x ≠ y := by rintro rfl; exact lt_irrefl _ f.1
  rcases MannaGuards.cover i j k x ij jk ki with h|h|h <;> subst x
  · rfl
  · rcases MannaGuards.cover i j k y ij jk ki with h|h|h <;> subst y
    · exact (MannaRaise.incoming e l bj f).elim
    · exact (xy rfl).elim
    · exact ((lt_irrefl _) (b.2.1 B bi f)).elim
  · rcases MannaGuards.cover i j k y ij jk ki with h|h|h <;> subst y
    · exact (MannaRaise.incoming e.swap r bk f).elim
    · exact ((lt_irrefl _) (b.2.2 B bi f)).elim
    · exact (xy rfl).elim
