import AFTD.Prelude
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
# mixed_manna_opposite_edge

Topic: fair_division   Node: dae901bb61f6

Provenance: helper lemma. IN-3546, OP-13, arXiv:1807.10684, Theorem 2. Structural step toward mixed_manna_stage_triangle. See state/campaigns/manna3546/NOTES.md.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Suppose A is a maximal ready stage for i with failure toward j. Write x=U_i(A). Let b be the largest j utility in the following two classes of assignments W, or MannaRays.bot v j if neither exists. The first class has j failing toward k with U_i(W)>x. The second has j failing toward i with no assignment Y that gives i more than x, gives j strictly more than at W and keeps k at least as well off as at W. Among assignments that give i more than x and j more than b, one can maximize k and then j and choose an efficient representative P. Its k utility strictly exceeds that of any assignment in which i gets more than x and k fails toward j. At P, k fails toward i. When b is attained the witness can be taken in the first class or with j failing toward i and k getting strictly more than at P.
-/

namespace MannaBank
open MannaBoundary MannaSplit MannaTrack MannaSweep MannaLink MannaSwitch MannaGuarantee MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C D E P W : Assignment m} {b : ℝ}
set_option maxHeartbeats 1400000

def brake (v : Profile m) (i j k : Fin 3) (A W : Assignment m) :=
  (fails v W j k ∧ own v i A < own v i W) ∨
  (fails v W j i ∧ ∀ Y, own v i A < own v i Y → own v j W < own v j Y → own v k Y < own v k W)

def admissible (v : Profile m) (i j _k : Fin 3) (A : Assignment m) (b : ℝ) (P : Assignment m) :=
  own v i A < own v i P ∧ b < own v j P

structure Bank (v : Profile m) (i j k : Fin 3) (A : Assignment m) (b : ℝ) (P : Assignment m) : Prop where
  bound : MannaRays.isTop v j (brake v i j k A) b
  right : admissible v i j k A b P
  high : ∀ W, fails v W k j → own v i A < own v i W → own v k W < own v k P
  best : ∀ D, admissible v i j k A b D → own v k D ≤ own v k P ∧
    (own v k P ≤ own v k D → own v j D ≤ own v j P)
  eff : efficient v P
  bad : fails v P k i

lemma clearsH (h : MannaRays.isTop v j (brake v i j k A) b)
    (l : b < own v j P) : holds v i k j P := by
  intro X E r W f u
  by_contra! s
  obtain ⟨Z,⟨g,z⟩,top⟩ := chooseMax
    (fun Z => fails v Z j i ∧ own v k X < own v k Z) (own v j) ⟨W,f,u⟩
  have t := l.trans_le (s.trans (top W ⟨f,u⟩))
  apply t.not_ge (h.2.1 Z (Or.inr ⟨g,?_⟩))
  intro Y yi yj
  by_contra! yk
  have e := yi.trans_le (r.2.1.2.2 Y ⟨z.trans_le yk,
    fun Q q x => (top Q ⟨q,x⟩).trans_lt yj⟩).1
  exact (t.trans (r.2.1.1.2 Z g z)).not_ge (h.2.1 E (Or.inl ⟨r.2.2,e⟩))

lemma endpointAdmissible (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j) (e : endpoint v i j k A E)
    (h : MannaRays.isTop v j (brake v i j k A) b) : admissible v i j k A b E := by
  refine ⟨e.1.1,?_⟩
  rcases h.2.2 with l|⟨W,⟨w,r⟩|⟨w,r⟩,l⟩
  · exact l.trans_lt (MannaRays.lo v j E)
  · exact l.trans_lt (jHigh hs ij jk ki e W w r)
  obtain ⟨Y,yi,yj,yk⟩ := MannaCycle.crossing v hs i j k ij jk ki A W f w
  have u : own v k A ≤ own v k Y := by
    rcases le_total (own v k A) (own v k W) with l|l
    · exact (le_min le_rfl l).trans yk
    exact ((r Y yi yj).not_ge ((le_min l le_rfl).trans yk)).elim
  exact l.trans_lt (yj.trans_le (e.2.2 Y ⟨yi,fun Z g z =>
    (a.1.1.2.1.2.2 Z z.le g).trans_le u⟩).1)

lemma force (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j)
    (bound : MannaRays.isTop v j (brake v i j k A) b) (r : admissible v i j k A b P)
    (h : ∀ W, fails v W k j → own v i A < own v i W → own v k W < own v k P)
    (p : efficient v P)
    (top : ∀ D, own v i A < own v i D → own v k P ≤ own v k D → own v j D ≤ own v j P) :
    fails v P k i := by
  by_contra ng
  have w : window v i j k A P :=
    ⟨⟨r.1,h⟩, clearsH bound r.2,fun W g t => (bound.2.1 W (Or.inl ⟨g,t⟩)).trans_lt r.2⟩
  have back := MannaSwitch.back hs ij jk ki a f p w ng
  apply r.2.not_ge (bound.2.1 P (Or.inr ⟨back,?_⟩))
  exact fun Y y jh => lt_of_not_ge fun kh => jh.not_ge (top Y y kh)

lemma existsBank (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j) :
    ∃ b P, Bank v i j k A b P := by
  obtain ⟨E,e⟩ := MannaTrack.result hs ij jk ki a f
  obtain ⟨b,h⟩ := MannaRays.existsTop v j (brake v i j k A)
  have er := endpointAdmissible hs ij jk ki a f e.2.1 h
  obtain ⟨X,x,top⟩ := chooseMax (admissible v i j k A b) (own v k) ⟨E,er⟩
  obtain ⟨Y,⟨y,z⟩,mx⟩ := chooseMax
    (fun Y => admissible v i j k A b Y ∧ own v k X ≤ own v k Y)
    (own v j) ⟨X,x,le_rfl⟩
  obtain ⟨P,p,u⟩ := improve v Y
  have r : admissible v i j k A b P := ⟨y.1.trans_le (u i),y.2.trans_le (u j)⟩
  have l := z.trans (u k)
  have hK (W) (g : fails v W k j) (t : own v i A < own v i W) :=
    (e.2.1.1.2 W g t).trans_le ((top E er).trans l)
  have hJ (D) (d : admissible v i j k A b D) (k' : own v k P ≤ own v k D) :=
    (mx D ⟨d,l.trans k'⟩).trans (u j)
  refine ⟨b,P,h,r,hK,fun D d => ⟨(top D d).trans l,hJ D d⟩,p,
    force hs ij jk ki a f h r hK p ?_⟩
  intro D di dk
  exact le_of_not_gt fun w => w.not_ge (hJ D ⟨di,r.2.trans w⟩ dk)

lemma Bank.reverse (q : Bank v i j k A b P) (g : fails v W j i)
    (l : own v k P < own v k W) : own v j W ≤ b := by
  by_contra! h
  exact h.not_ge (q.bound.2.1 W (Or.inr ⟨g,fun Y yi yj =>
    (q.best Y ⟨yi,h.trans yj⟩).1.trans_lt l⟩))

lemma Bank.closed (q : Bank v i j k A b P) (g : fails v W j i)
    (l : own v k P ≤ own v k W) : own v j W < own v j P := by
  by_contra! h
  exact (q.right.2.trans_le h).not_ge (q.bound.2.1 W (Or.inr ⟨g,fun Y yi yj =>
    lt_of_not_ge fun yk => (h.trans_lt yj).not_ge
      ((q.best Y ⟨yi,q.right.2.trans (h.trans_lt yj)⟩).2 (l.trans yk))⟩))

lemma Bank.witness (q : Bank v i j k A b P) :
    b = MannaRays.bot v j ∨ ∃ W, own v j W = b ∧
     ((fails v W j k ∧ own v i A < own v i W) ∨ (fails v W j i ∧ own v k P < own v k W)) := by
  rcases q.bound.2.2 with e|⟨W,g|⟨g,h⟩,e⟩
  · exact Or.inl e
  · exact Or.inr ⟨W,e.symm,Or.inl g⟩
  exact Or.inr ⟨W,e.symm,Or.inr ⟨g,h P q.right.1 (e.symm.trans_lt q.right.2)⟩⟩

end MannaBank
open MannaBoundary MannaSplit MannaTrack MannaBank MixedManna

theorem mixed_manna_opposite_edge (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (hs : MannaCycle.same v) (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A : Fin m → Fin 3) (a : maximal v i j k A) (f : fails v A i j) :
    ∃ b P, Bank v i j k A b P ∧ (b = MannaRays.bot v j ∨ ∃ W, own v j W = b ∧
     ((fails v W j k ∧ own v i A < own v i W) ∨ (fails v W j i ∧ own v k P < own v k W))) := by
  obtain ⟨b,P,q⟩ := existsBank hs ij jk ki a f
  exact ⟨b,P,q,q.witness⟩
