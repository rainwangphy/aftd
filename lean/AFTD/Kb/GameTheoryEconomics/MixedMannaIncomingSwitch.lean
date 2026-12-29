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
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceThreePairs
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# mixed_manna_incoming_switch

Topic: fair_division   Node: 828418e10582

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. A step in the maximal ready triangle argument for ef1_po_mixed_manna_three_agents, using mixed_manna_no_reverse_stages, mixed_manna_opposite_violations and mixed_manna_minimax_frontier.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Suppose there are two qualified failures toward the same agent i, from j at A and k at B. In detail, every k to i failure with strictly higher j utility than A gives k strictly less than A, and the analogous property holds with j and k interchanged for B. Suppose j gets strictly more at B than A. The source at A clears all readiness bounds imposed on j by terminal k to i records, and the source at B clears the bounds imposed on k by terminal j to i records. Then there is an EF1 and Pareto optimal allocation. Neither starting allocation must be efficient or meet a minimax quota.
-/

namespace MannaSwitch
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MannaLink MannaTrack MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C D E F : Assignment m}
set_option maxHeartbeats 1000000

def corner (v : Profile m) (i j k : Fin 3) (A B : Assignment m) :=
  fails v A j i ∧ fails v B k i ∧ own v j A < own v j B ∧ own v k B < own v k A ∧
    (∀ W, fails v W j i → own v k B < own v k W → own v j W ≤ own v j A) ∧
    (∀ W, fails v W k i → own v j A < own v j W → own v k W ≤ own v k B)

lemma corner.swap (c : corner v i j k A B) : corner v i k j B A :=
  ⟨c.2.1,c.1,c.2.2.2.1,c.2.2.1,c.2.2.2.2.2,c.2.2.2.2.1⟩

lemma corner.qualified (c : corner v i j k A B) : qual v j i k A :=
  ⟨c.1,fun W f w => (c.2.2.2.2.2 W f w).trans_lt c.2.2.2.1⟩

lemma corner.box (c : corner v i j k A B) :
    region v j i k A C ↔ own v j A < own v j C ∧ own v k B < own v k C :=
  ⟨fun t => ⟨t.1,t.2 B c.2.1 c.2.2.1⟩,fun t =>
    ⟨t.1,fun W f w => (c.2.2.2.2.2 W f w).trans_lt t.2⟩⟩

lemma corner.turn (c : corner v i j k A B) (r : region v j i k A C) :
    region v k i j B C := c.swap.box.mpr (c.box.mp r).symm

lemma junction (a : qual v j i k A) (ab : own v j A < own v j B) (b : qual v k i j B) :
    ∃ C D, corner v i j k C D ∧ own v j A ≤ own v j C ∧ own v k B ≤ own v k D := by
  obtain ⟨C,⟨c,cb⟩,mx⟩ := chooseMax
    (fun C => qual v j i k C ∧ own v j C < own v j B) (own v j) ⟨A,a,ab⟩
  obtain ⟨D,⟨d,cd⟩,my⟩ := chooseMax
    (fun D => fails v D k i ∧ own v j C < own v j D) (own v k) ⟨B,b.1,cb⟩
  have bd := my B ⟨b.1,cb⟩
  refine ⟨C,D,⟨c.1,d,cd,c.2 D d cd,?_,fun W f w => my W ⟨f,w⟩⟩,mx A ⟨a,ab⟩,bd⟩
  intro W f w
  by_contra! t
  exact t.not_ge (mx W ⟨⟨f,fun X g l => (my X ⟨g,t.trans l⟩).trans_lt w⟩,b.2 W f (bd.trans_lt w)⟩)

lemma alternatives (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hn : ¬ ∃ W, fair v W ∧ efficient v W) (c : corner v i j k A B)
    (r : region v j i k A E) (p : efficient v E)
    (best : ∀ W, region v j i k A W → own v i W ≤ own v i E) :
    fails v E j k ∨ fails v E k j := by
  have bad : ¬ fair v E := fun h => hn ⟨E,h,p⟩
  unfold fair at bad
  push Not at bad
  obtain ⟨x,y,f,g⟩ := bad
  have u : fails v E x y := ⟨f,g⟩
  have xy : x ≠ y := by rintro rfl; exact lt_irrefl _ f
  have t := c.turn r
  rcases MannaGuards.cover i j k x ij jk ki with e|e|e <;> subst x
  · rcases MannaGuards.cover i j k y ij jk ki with e|e|e <;> subst y
    · exact (xy rfl).elim
    · obtain ⟨W,wj,wi,wk⟩ := MannaCycle.crossing v hs j i k ij.symm ki.symm jk.symm A E c.1 u
      exact (wi.not_ge (best W (c.box.mpr ⟨wj,(lt_min c.2.2.2.1 t.1).trans_le wk⟩))).elim
    · obtain ⟨W,wk,wi,wj⟩ := MannaCycle.crossing v hs k i j ki ij jk B E c.2.1 u
      exact (wi.not_ge (best W (c.box.mpr ⟨(lt_min c.2.2.1 r.1).trans_le wj,wk⟩))).elim
  · rcases MannaGuards.cover i j k y ij jk ki with e|e|e <;> subst y
    · exact ((lt_irrefl _) (t.2 E u t.1)).elim
    · exact (xy rfl).elim
    · exact Or.inl u
  · rcases MannaGuards.cover i j k y ij jk ki with e|e|e <;> subst y
    · exact ((lt_irrefl _) (r.2 E u r.1)).elim
    · exact Or.inr u
    · exact (xy rfl).elim

lemma clash (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hn : ¬ ∃ W, fair v W ∧ efficient v W) (c : corner v i j k A B)
    (h : holds v i j k B) (g : holds v i k j A) : False := by
  obtain ⟨E,e⟩ := existsEnd ki.symm jk.symm c.qualified
  obtain ⟨F,f⟩ := existsEnd ij jk c.swap.qualified
  have nj : ¬ fails v E k j := fun u =>
    (lt_irrefl _) (h A E ⟨c.qualified,e,u⟩ B c.2.1 c.2.2.1)
  have nk : ¬ fails v F j k := fun u =>
    (lt_irrefl _) (g B F ⟨c.swap.qualified,f,u⟩ A c.1 c.2.2.2.1)
  have top (W) (w : region v j i k A W) := (e.2.2 W w).1
  have r := c.swap.turn f.1
  have eq : own v i E ≤ own v i F := (f.2.2 E (c.turn e.1)).1
  have ej := (alternatives hs ij jk ki hn c e.1 e.2.1 top).resolve_right nj
  have fk := (alternatives hs ij jk ki hn c r f.2.1
    (fun W w => (top W w).trans eq)).resolve_left nk
  obtain ⟨P,p⟩ := frontier hs ij jk ki (t:=own v i E) ⟨E,le_rfl⟩
  have pr : region v j i k A P := c.box.mpr
    ⟨e.1.1.trans (p.1.2.1 E le_rfl ej),f.1.1.trans (p.1.2.2 F eq fk)⟩
  rcases alternatives hs ij jk ki hn c pr p.2.1
      (fun W w => (top W w).trans p.1.1) with w|w
  · exact lt_irrefl _ (p.1.2.1 P p.1.1 w)
  · exact lt_irrefl _ (p.1.2.2 P p.1.1 w)

end MannaSwitch

open MannaBoundary MannaSplit MannaSweep MannaTrack MixedManna

theorem mixed_manna_incoming_switch (m : ℕ) (v : Fin 3 → Fin m → ℝ) (hs : MannaCycle.same v)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A B : Fin m → Fin 3) (a : qual v j i k A) (b : qual v k i j B)
    (ab : own v j A < own v j B) (ha : holds v i k j A) (hb : holds v i j k B) :
    ∃ P, fair v P ∧ efficient v P := by
  obtain ⟨C,D,c,u,w⟩ := MannaSwitch.junction a ab b
  by_contra hn
  exact MannaSwitch.clash hs ij jk ki hn c
    (fun X Y t W f l => (hb X Y t W f l).trans_le w)
    (fun X Y t W f l => (ha X Y t W f l).trans_le u)
