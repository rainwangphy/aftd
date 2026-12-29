import AFTD.Prelude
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
# mixed_manna_no_reverse_stages

Topic: fair_division   Node: 20b5259084c7

Provenance: helper lemma. IN-3334. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Extend the projected frontier of mixed_manna_minimax_frontier and the opposite-failure crossing in mixed_manna_opposite_violations to failures witnessed at other allocations.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. For every three distinct agents i,j,k some maximal ready stage for i exists, and if i fails toward j at any maximal ready stage for i, then j does not fail toward i at any maximal ready stage for j.
-/

namespace MannaTrack
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MannaLink MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C D E : Assignment m}
set_option maxHeartbeats 1200000

def terminal (v : Profile m) (i j k : Fin 3) (A E : Assignment m) :=
  qual v i j k A ∧ endpoint v i j k A E ∧ fails v E k i

def holds (v : Profile m) (i j k : Fin 3) (C : Assignment m) :=
  ∀ A E, terminal v j i k A E →
    ∀ W, fails v W k i → own v j A < own v j W → own v k W < own v k C

def ready (v : Profile m) (i j k : Fin 3) (C : Assignment m) :=
  eligible v i j k C ∧ holds v i j k C ∧ holds v i k j C

def maximal (v : Profile m) (i j k : Fin 3) (C : Assignment m) :=
  ready v i j k C ∧ ∀ D, ready v i j k D → own v i D ≤ own v i C

lemma ready.swap (c : ready v i j k C) : ready v i k j C :=
  ⟨MannaLink.swap c.1,c.2.2,c.2.1⟩

lemma maximal.swap (c : maximal v i j k C) : maximal v i k j C :=
  ⟨c.1.swap,fun B b => c.2 B b.swap⟩

theorem beginAt (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    {t : ℝ} (h : covers v i t) (b : edge v i j k t B) : holds v i j k B := by
  intro A E a W f w
  obtain ⟨X,d⟩ := (oldTarget hs ij.symm ki.symm jk.symm a.1 a.2.1 a.2.2).1
  obtain ⟨l,p⟩ := h X
  exact (a.2.1.1.2 W f w).trans (b.1.2.2 E (p.trans (d l)) a.2.2)

theorem existsMax (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    ∃ C, maximal v i j k C := by
  obtain ⟨t,h,D,d⟩ := minimum v i
  obtain ⟨⟨C,c⟩,s⟩ := mixed_manna_minimax_frontier m v hs i j k ij jk ki t h
  have u := c.1.1
  have r : ready v i j k C :=
    ⟨⟨c.2.1,⟨le_rfl,fun E e f => c.1.2.1 E (u.trans e) f,
      fun E e f => c.1.2.2 E (u.trans e) f⟩,⟨D,fun l => (d l).trans u⟩,s _ c⟩,
      beginAt hs ij jk ki h c,beginAt hs ki.symm jk.symm ij.symm h c.swap⟩
  exact chooseMax (ready v i j k) (own v i) ⟨C,r⟩

theorem reverseStep (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (c : holds v i j k C) (f : fails v C i j) (a : terminal v j i k A E) :
    own v i C < own v i E := by
  obtain ⟨R,rj,ri,rk⟩ := MannaCycle.crossing v hs j i k ij.symm ki.symm jk.symm A C a.1.1 f
  exact ri.trans_le (a.2.1.2.2 R ⟨rj,fun W g w =>
    (lt_min (a.1.2 W g w) (c A E a W g w)).trans_le rk⟩).1

theorem reverseHold (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (c : holds v i j k C) (f : fails v C i j) (d : endpoint v i j k C D) :
    holds v i j k D := by
  intro A E a W g w
  exact (a.2.1.1.2 W g w).trans (d.1.2 E a.2.2 (reverseStep hs ij jk ki c f a))

theorem chainHold (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (f : qual v i j k C) (d : endpoint v i j k C D) :
    holds v i k j D := by
  intro A E a W g w
  by_cases h : own v i C < own v i E
  · exact (a.2.1.1.2 W g w).trans (jHigh hs ij jk ki d E a.2.2 h)
  have low (H : Assignment m) (b : fails v H k j) (l : own v i C < own v i H) :
      own v k H < own v k A := by
    by_contra! hi
    obtain ⟨R,rk,rj,ri⟩ := MannaCycle.crossing v hs k j i jk.symm ij.symm ki.symm H E b a.2.2
    have r : region v k i j A R := ⟨hi.trans_lt rk,fun X x u => (a.2.1.1.2 X x u).trans rj⟩
    exact rj.not_ge ((a.2.1.2.2 R r).2 ((le_min ((le_of_not_gt h).trans l.le) le_rfl).trans ri))
  obtain ⟨R,ri,rj,rk⟩ := MannaCycle.crossing v hs i j k ij jk ki C W f.1 g
  exact rj.trans_le (d.2.2 R ⟨ri,fun H b l =>
    (lt_min (f.2 H b l) ((low H b l).trans w)).trans_le rk⟩).1

theorem result (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j) :
    ∃ E, terminal v i j k A E := by
  have p : qual v i j k A := ⟨f,fun C g h => a.1.1.2.1.2.2 C h.le g⟩
  obtain ⟨B,e⟩ := existsEnd jk ki p
  refine ⟨B,p,e,?_⟩
  by_contra ng
  apply e.1.1.not_ge (a.2 B ?_)
  obtain ⟨D,d⟩ := a.1.1.2.2.1
  refine ⟨⟨e.2.1,⟨le_rfl,?_,?_⟩,⟨D,fun l => (d l).trans e.1.1.le⟩,?_⟩,
    reverseHold hs ij jk ki a.1.2.1 f e,chainHold hs ij jk ki p e⟩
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

theorem exclusion (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j)
    (b : maximal v j k i B) (g : fails v B j i) : False := by
  obtain ⟨E,e⟩ := result hs ij jk ki a f
  obtain ⟨F,d⟩ := result hs ij.symm ki.symm jk.symm b.swap g
  have r := reverseStep hs ij jk ki a.1.2.1 f d
  have s := reverseStep hs ij.symm ki.symm jk.symm b.1.2.2 g e
  exact (e.2.1.1.2 F d.2.2 r).not_ge (d.2.1.1.2 E e.2.2 s).le

end MannaTrack
open MannaTrack MannaBoundary MannaSplit MannaLink MixedManna

theorem mixed_manna_no_reverse_stages (m : ℕ) (v : Fin 3 → Fin m → ℝ) (hs : MannaCycle.same v)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    (∃ A, MannaTrack.maximal v i j k A) ∧
    ∀ A B, MannaTrack.maximal v i j k A → fails v A i j →
      MannaTrack.maximal v j k i B → ¬ fails v B j i := by
  exact ⟨existsMax hs ij jk ki,fun _ _ a f b g => exclusion hs ij jk ki a f b g⟩
