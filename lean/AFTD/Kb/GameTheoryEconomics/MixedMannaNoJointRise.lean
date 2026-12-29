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
# mixed_manna_no_joint_rise

Topic: fair_division   Node: 244052f52c89

Provenance: helper lemma. IN-3334, OP-13, arXiv:1807.10684. A step in mixed_manna_stage_triangle. Argument and tests in state/campaigns/ef1_po_mixed_manna_three_agents/in3334.md. Uses mixed_manna_no_reverse_stages, mixed_manna_opposite_violations and mixed_manna_complaint_path.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Fix m, the three rows v indexed by Fin 3, distinct i,j,k and allocations A,B. Suppose A is a maximal ready stage for i with a failure i toward j and B is a maximal ready stage for j with a failure j toward k. For any real b satisfying MannaRise.cut v i j k A B b there is no allocation D satisfying MannaRise.higher v i j k A b D. Here cut means b is the maximum of U_j(B) and the j utilities at all j toward k failures with i utility strictly above U_i(A). Higher means i strictly beats U_i(A), j strictly beats b, k strictly beats every k utility at a k toward i failure with j utility strictly above b, and the readiness condition on k from all terminal i toward j records holds. All cutoff witnesses range over complete allocations, including inefficient ones.
-/

namespace MannaRise
open MannaBoundary MannaSplit MannaTrack
variable {m : ℕ}
def cut (v : Fin 3 → Fin m → ℝ) (i j k : Fin 3) (A B : Fin m → Fin 3) (b : ℝ) : Prop :=
  own v j B ≤ b ∧
  (∀ W, fails v W j k → own v i A < own v i W → own v j W ≤ b) ∧
  (b = own v j B ∨ ∃ W, fails v W j k ∧ own v i A < own v i W ∧ own v j W = b)
def higher (v : Fin 3 → Fin m → ℝ) (i j k : Fin 3) (A : Fin m → Fin 3) (b : ℝ)
    (D : Fin m → Fin 3) : Prop :=
  own v i A < own v i D ∧ b < own v j D ∧
  (∀ W, fails v W k i → b < own v j W → own v k W < own v k D) ∧ holds v j i k D
end MannaRise

namespace MannaDuo
open MannaBoundary MannaSplit MannaTrack MannaLink MannaGuarantee MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C D E : Assignment m}
set_option maxHeartbeats 800000

def obstruction (v : Profile m) (i j k : Fin 3) (D : Assignment m) :=
  ∃ W, fails v W i j ∧ own v i D ≤ own v i W ∧
    ∀ X, own v k W ≤ own v k X → own v i W < own v i X → own v j X ≤ own v j D

theorem alternative (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (p : efficient v D) (q : quota v i D)
    (l : live v i j k (own v i D) D) (r : live v j i k (own v j D) D)
    (h : holds v i j k D) :
    ready v i j k D ∨ obstruction v j i k D := by
  by_cases f : fails v D j i
  · right
    refine ⟨D,f,le_rfl,?_⟩
    intro X xk xj
    by_contra! xi
    apply p
    refine ⟨X,?_,j,xj⟩
    intro a
    rcases MannaGuards.cover i j k a ij jk ki with h|h|h <;> subst a
    · exact xi.le
    · exact xj.le
    · exact xk
  by_cases z : holds v i k j D
  · left
    refine ⟨⟨p,l,q,?_⟩,h,z⟩
    intro a b g
    have ab : a ≠ b := by rintro rfl; exact lt_irrefl _ g.1
    rcases MannaGuards.cover i j k a ij jk ki with ha|ha|ha <;> subst a
    · rfl
    · rcases MannaGuards.cover i j k b ij jk ki with e|e|e <;> subst b
      · exact (f g).elim
      · exact (ab rfl).elim
      · exact ((lt_irrefl _) (l.2.1 D le_rfl g)).elim
    · rcases MannaGuards.cover i j k b ij jk ki with e|e|e <;> subst b
      · exact ((lt_irrefl _) (r.2.2 D le_rfl g)).elim
      · exact ((lt_irrefl _) (l.2.2 D le_rfl g)).elim
      · exact (ab rfl).elim
  right
  unfold holds at z
  push Not at z
  obtain ⟨Y,Z,t,U,gu,uk,uj⟩ := z
  obtain ⟨W,⟨g,wk⟩,top⟩ := chooseMax
    (fun V => fails v V j i ∧ own v k Y < own v k V) (own v j) ⟨U,gu,uk⟩
  have wj := uj.trans (top U ⟨gu,uk⟩)
  refine ⟨W,g,wj,?_⟩
  intro X xk xj
  have zi := (t.2.1.2.2 X ⟨wk.trans_le xk,
    fun V vv vk => (top V ⟨vv,vk⟩).trans_lt xj⟩).1
  by_contra! xi
  exact (l.2.1 Z (xi.le.trans zi) t.2.2).not_ge (wj.trans (t.2.1.1.2 W g wk).le)

theorem eitherReady (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (p : efficient v D) (q : quota v i D) (s : quota v j D)
    (l : live v i j k (own v i D) D) (r : live v j i k (own v j D) D)
    (h : holds v i j k D) (u : holds v j i k D) :
    ready v i j k D ∨ ready v j i k D := by
  rcases alternative ij jk ki p q l r h with d|⟨Y,y,yj,hy⟩
  · exact Or.inl d
  rcases alternative ij.symm ki.symm jk.symm p s r l u with d|⟨X,x,xi,hx⟩
  · exact Or.inr d
  obtain ⟨Z,zi,zj,zk⟩ := MannaCycle.crossing v hs i j k ij jk ki X Y x y
  rcases le_total (own v k X) (own v k Y) with o|o
  · exact ((hx Z ((min_eq_left o).symm.le.trans zk) zi).not_gt (yj.trans_lt zj)).elim
  · exact ((hy Z ((min_eq_right o).symm.le.trans zk) zj).not_gt (xi.trans_lt zi)).elim

def joint (v : Profile m) (i j k : Fin 3) (A B D : Assignment m) :=
  own v i A < own v i D ∧ own v j B < own v j D ∧
  (∀ W, fails v W j k → own v i A < own v i W → own v j W < own v j D) ∧
  (∀ W, fails v W k i → own v j D ≤ own v j W → own v k W < own v k D) ∧
  holds v j i k D

lemma forward (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j) (d : joint v i j k A B D) :
    ∃ C, efficient v C ∧ joint v i j k A B C ∧
     (∀ W, own v j C ≤ own v j W → fails v W i k → own v i W < own v i C) := by
  obtain ⟨E,e⟩ := MannaTrack.result hs ij jk ki a f
  have spread (C : Assignment m) (ci : own v i A < own v i C)
      (ck : ∀ V, fails v V k i → own v j D ≤ own v j V → own v k V < own v k C) :
      holds v j i k C := by
    intro Y Z t W g h
    by_cases low : own v i Y < own v i D
    · have zj := (t.2.1.2.2 D ⟨low,d.2.2.2.2 Y Z t⟩).1
      exact (t.2.1.1.2 W g h).trans (ck Z t.2.2 zj)
    · have ej := (e.2.1.2.2 D ⟨d.1,d.2.2.2.2 A E e⟩).1
      exact (e.2.1.1.2 W g (d.1.trans ((le_of_not_gt low).trans_lt h))).trans (ck E e.2.2 ej)
  let P (X : Assignment m) := own v i A < own v i X ∧ own v j D ≤ own v j X ∧
    (∀ V, fails v V k i → own v j D ≤ own v j V → own v k V < own v k X)
  obtain ⟨X,hx,top⟩ := chooseMax P (own v i) ⟨D,d.1,le_rfl,d.2.2.2.1⟩
  obtain ⟨C,p,l⟩ := improve v X
  have ci := hx.1.trans_le (l i)
  have cj := hx.2.1.trans (l j)
  have ck : ∀ V, fails v V k i → own v j D ≤ own v j V → own v k V < own v k C :=
    fun V vv hv => (hx.2.2 V vv hv).trans_le (l k)
  refine ⟨C,p,⟨ci,d.2.1.trans_le cj,fun W g h => (d.2.2.1 W g h).trans_le cj,
    fun W g h => ck W g (cj.trans h),spread C ci ck⟩,?_⟩
  intro W w g
  by_contra! bad
  have ej := (e.2.1.2.2 D ⟨d.1,d.2.2.2.2 A E e⟩).1
  obtain ⟨Y,⟨fy,yj⟩,high⟩ := chooseMax
    (fun V => fails v V k i ∧ own v j D ≤ own v j V) (own v k) ⟨E,e.2.2,ej⟩
  obtain ⟨R,ri,rk,rj⟩ := MannaCycle.crossing v hs i k j ki.symm jk.symm ij.symm W Y g fy
  have rp : P R := ⟨ci.trans (bad.trans_lt ri),(le_min (cj.trans w) yj).trans rj,
    fun V vv hv => (high V ⟨vv,hv⟩).trans_lt rk⟩
  exact ri.not_ge (((top R rp).trans (l i)).trans bad)

theorem exclude (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j) (b : maximal v j k i B)
    (d : joint v i j k A B D) : False := by
  obtain ⟨C,p,c,high⟩ := forward hs ij jk ki a f d
  obtain ⟨E,e⟩ := MannaTrack.result hs ij jk ki a f
  have vc := c.2.2.2.2 A E e
  have hi : holds v i j k C := by
    intro X Y t W g w
    exact (t.2.1.1.2 W g w).trans (vc Y t.2.2 (reverseStep hs ij jk ki a.1.2.1 f t))
  obtain ⟨Y,q⟩ := a.1.1.2.2.1
  obtain ⟨Z,s⟩ := b.1.1.2.2.1
  have or := eitherReady hs ij jk ki p
    ⟨Y,fun z => (q z).trans c.1.le⟩ ⟨Z,fun z => (s z).trans c.2.1.le⟩
    ⟨le_rfl,fun W l g => c.2.2.1 W g (c.1.trans_le l),
      fun W l g => vc W g (c.1.trans_le l)⟩
    ⟨le_rfl,high,fun W l g => c.2.2.2.1 W g l⟩ hi c.2.2.2.2
  exact or.elim (fun h => c.1.not_ge (a.2 C h)) (fun h => c.2.1.not_ge (b.2 C h.swap))

end MannaDuo

theorem mixed_manna_no_joint_rise (m : ℕ) (v : Fin 3 → Fin m → ℝ) (hs : MannaCycle.same v)
    (i j k : Fin 3) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (A B : Fin m → Fin 3) (a : MannaTrack.maximal v i j k A) (f : MannaSplit.fails v A i j)
    (d : MannaTrack.maximal v j k i B) (g : MannaSplit.fails v B j k)
    (b : ℝ) (h : MannaRise.cut v i j k A B b) :
    ¬ ∃ D, MannaRise.higher v i j k A b D := by
  rintro ⟨D,di,dj,dk,dr⟩
  exact MannaDuo.exclude hs ij jk ki a f d
    (D := D) ⟨di,h.1.trans_lt dj,fun W g w => (h.2.1 W g w).trans_lt dj,
      fun W g w => dk W g (dj.trans_le w),dr⟩
