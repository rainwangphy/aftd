import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaTwoQuotaFailures
import AFTD.Kb.GameTheoryEconomics.MixedMannaWindowPayer
import AFTD.Kb.GameTheoryEconomics.MixedMannaCutPartition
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
# mixed_manna_joint_minimax_alternative

Topic: fair_division   Node: 5bb45fcfad1e

Provenance: original. Related work: IN-3423. Partial case of ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684, where Theorem 2 treats two agents. The internal mixed_manna_prescribed_agent_minimax gives one quota at a five-comparison allocation and mixed_manna_cyclic_complaints controls the exceptional directions. The new simultaneous quotas can be infeasible, which then forces a solution. See state/campaigns/ef1_po_mixed_manna_three_agents/in3423.md.

For three agents and any finite number of indivisible items with arbitrary real additive valuations, either an EF1 and Pareto efficient complete allocation exists, or there is a cyclic order i,j,k of the three agents with the following property for every rotation. There is a Pareto efficient complete allocation at which every agent reaches her minimax share, the target j strictly exceeds that share, and the only possible EF1 violation is from i to j. The allocation may depend on the rotation. A share is the minimum over all complete three-way partitions of the largest value of a part to that agent. Efficiency compares integral allocations, and EF1 permits deleting at most one item in total from the two compared bundles.
-/

namespace MannaFull
open MannaBoundary MannaSplit MannaLink MannaTrack MannaGuarantee MannaSweep MannaRays MixedManna Finset
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {X Y A B : Assignment m} {t : ℝ}
set_option maxHeartbeats 1700000

def record (v : Profile m) (i j : Fin 3) :=
  ∃ X, efficient v X ∧ (∀ l, quota v l X) ∧ (∃ D, ∀ l, value v D j l < own v j X) ∧
    ∀ s t, fails v X s t → s = i ∧ t = j

lemma join (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (e : efficient v X) (a : quota v i X) (b : ∃ D, ∀ l, value v D j l < own v j X)
    (c : quota v k X) (g : ∀ s t, fails v X s t → s = i ∧ t = j) : record v i j := by
  refine ⟨X,e,?_,b,g⟩
  intro l
  rcases MannaGuards.cover i j k l ij jk ki with p|p|p <;> subst l
  · exact a
  · obtain ⟨D,h⟩ := b
    exact ⟨D,fun z => (h z).le⟩
  exact c

lemma aboveZero (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : terminal v j k i A X) (q : quota v i X) : record v i j := by
  obtain ⟨p,e,f⟩ := a
  have lim (D : Assignment m) (h : own v i X < own v i D) (w : own v k D = own v k X) :
      own v j D ≤ own v j A := by
    by_contra! g
    exact h.not_ge ((e.2.2 D ⟨g,fun L z l => (e.1.2 L z l).trans h⟩).2 w.ge)
  have low : value v X j k ≤ own v j A := by
    obtain ⟨P,l,u,b⟩ := MannaCrest.flip v X i j k ij jk ki f
    exact le_of_not_gt fun h => (e.1.2 P l (h.trans_eq b.symm)).not_ge u.ge
  have both (D : Assignment m) (d : own v i X < value v D i j)
      (h : own v k D = own v k X) : value v D j i ≤ own v j A := by
    let P := Equiv.swap i j ∘ D
    have bi : allocation_bundle P i = allocation_bundle D j := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap i j) D j
    have bj : allocation_bundle P j = allocation_bundle D i := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap i j) D i
    have bk : allocation_bundle P k = allocation_bundle D k := by
      simpa only [Equiv.swap_apply_of_ne_of_ne ki jk.symm] using bundle_relabel (Equiv.swap i j) D k
    have z := lim P (by simpa only [own,value,bi] using d) (by simpa only [own,value,bk] using h)
    simpa only [own,value,bj] using z
  obtain ⟨D,di,dj,dk,ds⟩ := MannaThird.parts v i j k ij jk ki X f
  have b : ∃ C, ∀ l, value v C j l < own v j X := by
    refine ⟨D,fun l => lt_of_le_of_lt ?_ e.1.1⟩
    rcases MannaGuards.cover i j k l ij jk ki with r|r|r <;> subst l
    · exact both D dj dk
    · exact lim D di dk
    have dg : value v D j k = value v X j k := by
      linarith only [ds,MannaGuarantee.total v j k i jk ki ij D,MannaGuarantee.total v j k i jk ki ij X]
    exact dg.trans_le low
  refine join ij jk ki e.2.1 q b (oldTarget hs jk ki ij p e f).1 ?_
  have jk' : ¬ fails v X j k := fun g => g.1.not_ge (low.trans e.1.1.le)
  have ji' : ¬ fails v X j i := fun g => g.1.not_ge ((both X f.1 rfl).trans e.1.1.le)
  have ki' : ¬ fails v X k i := fun g => (lt_irrefl _) (jHigh hs jk ki ij e X g e.1.1)
  have kj' : ¬ fails v X k j := fun g => (lt_irrefl _) (above hs jk ki ij p e X g le_rfl)
  have ik' : ¬ fails v X i k := fun g => (lt_irrefl _) (e.1.2 X g e.1.1)
  intro s t g
  have ne : s ≠ t := by rintro rfl; exact lt_irrefl _ g.1
  rcases MannaGuards.cover i j k s ij jk ki with u|u|u <;>
    rcases MannaGuards.cover i j k t ij jk ki with l|l|l <;> subst s <;> subst t <;>
      first | exact ⟨rfl,rfl⟩ | exact (ne rfl).elim | exact (ji' g).elim | exact (jk' g).elim |
        exact (ki' g).elim | exact (kj' g).elim | exact (ik' g).elim

lemma split (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x : fails v X j k) (p : t ≤ own v i X)
    (y : fails v Y i j) (u : t ≤ own v i Y) (q : quota v k Y) :
    ∃ D, t ≤ own v i D ∧ own v j X < own v j D ∧ quota v k D := by
  obtain ⟨C,h,H,r,sum⟩ := MannaThird.parts v j k i jk ki ij X x
  obtain ⟨s,c,A,d⟩ := minimum v k
  have quota_of (D : Assignment m) (l : s ≤ own v k D) : quota v k D :=
    ⟨A,fun z => (d z).trans l⟩
  obtain ⟨l,g⟩ := c C
  rcases MannaGuards.cover i j k l ij jk ki with w|w|w <;> subst l
  · obtain ⟨P,f,a,b⟩ := MannaCrest.flip v X j k i jk ki ij x
    obtain ⟨R,ri,rj,rk⟩ := MannaCycle.crossing v hs i j k ij jk ki Y P y f
    have pn : s ≤ own v k P := by
      rw [b]
      linarith only [g,sum,MannaGuarantee.total v k i j ki ij jk X,
        MannaGuarantee.total v k i j ki ij jk C]
    obtain ⟨B,d'⟩ := q
    obtain ⟨o,z⟩ := c B
    exact ⟨R,u.trans ri.le,a.symm.trans_lt rj,quota_of R ((le_min (z.trans (d' o)) pn).trans rk)⟩
  · let D := Equiv.swap j k ∘ C
    have bj : allocation_bundle D j = allocation_bundle C k := by
      simpa only [Equiv.swap_apply_right] using bundle_relabel (Equiv.swap j k) C k
    have bk : allocation_bundle D k = allocation_bundle C j := by
      simpa only [Equiv.swap_apply_left] using bundle_relabel (Equiv.swap j k) C j
    have bi : allocation_bundle D i = allocation_bundle C i := by
      simpa only [Equiv.swap_apply_of_ne_of_ne ij ki.symm] using bundle_relabel (Equiv.swap j k) C i
    refine ⟨D,?_,?_,quota_of D ?_⟩
    · simpa only [own,value,bi] using p.trans_eq r.symm
    · simpa only [own,value,bj] using H
    · simpa only [own,value,bk] using g
  exact ⟨C,p.trans_eq r.symm,h,quota_of C g⟩

lemma up {l : Fin 3} (q : quota v l X) (g : own v l X ≤ own v l Y) : quota v l Y := by
  obtain ⟨D,h⟩ := q
  exact ⟨D,fun s => (h s).trans g⟩

lemma frontier (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x : fails v X j k) (p : t ≤ own v i X)
    (y : fails v Y i j) (u : t ≤ own v i Y) (q : quota v k Y)
    (r : ∀ W, fails v W j k → t ≤ own v i W → own v j W ≤ own v j X) :
    ∃ P, edge v i j k t P ∧ own v j X < own v j P ∧ quota v k P := by
  obtain ⟨D,di,dj,dk⟩ := MannaFull.split hs ij jk ki x p y u q
  obtain ⟨L,⟨l,z⟩,top⟩ := chooseMax (fun L => t ≤ own v i L ∧ own v j X < own v j L)
    (own v k) ⟨D,di,dj⟩
  obtain ⟨B,⟨a,b,c⟩,best⟩ := chooseMax
    (fun B => t ≤ own v i B ∧ own v j X < own v j B ∧ own v k L ≤ own v k B)
    (own v j) ⟨L,l,z,le_rfl⟩
  obtain ⟨P,e,h⟩ := improve v B
  have ip := a.trans (h i)
  have jp := b.trans_le (h j)
  have kp := c.trans (h k)
  refine ⟨P,⟨⟨ip,fun W g f => (r W f g).trans_lt jp,?_⟩,e,?_⟩,jp,
    MannaFull.up dk ((top D ⟨di,dj⟩).trans kp)⟩
  · intro W w f
    obtain ⟨C,jc,kc,ic⟩ := MannaCycle.crossing v hs j k i jk ki ij X W x f
    exact kc.trans_le ((top C ⟨(le_min p w).trans ic,jc⟩).trans kp)
  intro W w g f
  exact ⟨(best W ⟨w,jp.trans_le g,kp.trans f⟩).trans (h j),
    (top W ⟨w,jp.trans_le g⟩).trans kp⟩

lemma cyclic (hs : MannaCycle.same v) (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (tri : triangle v i j k) :
    record v i j := by
  obtain ⟨t,h,D,d⟩ := minimum v i
  rcases le_or_gt t (H v i j k) with l|l
  · obtain ⟨A,E,e,_,w,_⟩ := MannaRays.first hs jk ki ij (MannaRays.turn tri)
    exact aboveZero hs ij jk ki e ⟨D,fun x => (d x).trans (l.trans w.le)⟩
  have base (W : Assignment m) (q : quota v i W) : t ≤ own v i W := by
    obtain ⟨C,c⟩ := q
    obtain ⟨o,p⟩ := h C
    exact p.trans (c o)
  obtain ⟨Z,f,⟨q,_⟩,w,_⟩ := mixed_manna_two_quota_failures m v hs hn j k i jk ki ij
    (MannaRays.turn tri)
  obtain ⟨Y,g,⟨u,_⟩,b,_⟩ := mixed_manna_two_quota_failures m v hs hn i j k ij jk ki tri
  obtain ⟨X,⟨x,y⟩,best⟩ := chooseMax (fun X => fails v X j k ∧ t ≤ own v i X)
    (own v j) ⟨Z,f,base Z w⟩
  obtain ⟨P,e,p,kp⟩ := MannaFull.frontier hs ij jk ki x y g (base Y u) b
    (fun W a c => best W ⟨a,c⟩)
  have ne : ¬ fails v P i k := by
    intro n
    obtain ⟨_,_,_,_,_,_,_,a,c⟩ := tri
    exact MannaCascade.ban hs ki ij jk hn a c
      ⟨n,fun W z t => e.1.2.1 W (e.1.1.trans t.le) z⟩
      (held (l.trans_le e.1.1)) (MannaTrack.beginAt hs ki.symm jk.symm ij.symm h e.swap)
  obtain ⟨S,s⟩ := q
  refine join ij jk ki e.2.1 ⟨D,fun z => (d z).trans e.1.1⟩
    ⟨S,fun z => ((s z).trans (best Z ⟨f,base Z w⟩)).trans_lt p⟩ kp ?_
  intro x y d
  have ex := MannaGuarantee.one ij jk ki e h x y d
  subst x
  refine ⟨rfl,?_⟩
  rcases MannaGuards.cover i j k y ij jk ki with a|a|a <;> subst y
  · exact (lt_irrefl _ d.1).elim
  · rfl
  exact (ne d).elim

lemma lift (v : Profile m) (r : record (MannaUnify.clip v) i j) : record v i j := by
  obtain ⟨X,p,q,⟨D,d⟩,g⟩ := r
  have e := MannaUnify.clip_eq v X p
  have bound (A : Assignment m) (u l : Fin 3) :
      value v A u l ≤ value (MannaUnify.clip v) A u l :=
    sum_le_sum fun x _ => MannaUnify.clip_point_le v u x
  refine ⟨X,?_,?_,⟨D,fun z => ((bound D j z).trans_lt (d z)).trans_eq (e j)⟩,
    fun u w f => g u w (MannaUnify.clip_fail v X p u w f)⟩
  · rintro ⟨B,h,l,u⟩
    exact p ⟨B,fun z => (e z).trans_le ((h z).trans (bound B z z)),l,
      (e l).trans_lt (u.trans_le (bound B l l))⟩
  intro z
  obtain ⟨C,c⟩ := q z
  exact ⟨C,fun l => ((bound C z l).trans (c l)).trans_eq (e z)⟩

end MannaFull
open MannaBoundary MannaSplit MannaTrack MannaFull MixedManna

theorem mixed_manna_joint_minimax_alternative (m : ℕ) (v : Fin 3 → Fin m → ℝ) :
    (∃ A, fair v A ∧ efficient v A) ∨
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ record v i j ∧ record v j k ∧ record v k i := by
  let u := MannaUnify.clip v
  have hs : MannaCycle.same u := MannaUnify.clip_sign v
  by_cases hn : ∃ A, fair u A ∧ efficient u A
  · obtain ⟨A,f,p⟩ := hn
    exact .inl ⟨A,MannaUnify.lower v A f p⟩
  right
  obtain ⟨A,x⟩ := MannaTrack.existsMax (i:=0) (j:=1) (k:=2) hs (by decide) (by decide) (by decide)
  obtain ⟨i,j,k,ij,jk,ki,t⟩ :
      ∃ i j k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ triangle u i j k := by
    rcases MannaTrack.alternatives hn (by decide) (by decide) (by decide) x with f|f
    · exact ⟨0,1,2,by decide,by decide,by decide,
        MannaTrack.rotate hs hn (by decide) (by decide) (by decide) x f⟩
    exact ⟨0,2,1,by decide,by decide,by decide,
      MannaTrack.rotate hs hn (by decide) (by decide) (by decide) x.swap f⟩
  exact ⟨i,j,k,ij,jk,ki,MannaFull.lift v (cyclic hs hn ij jk ki t),
    MannaFull.lift v (cyclic hs hn jk ki ij (MannaRays.turn t)),
    MannaFull.lift v (cyclic hs hn ki ij jk (MannaRays.turn (MannaRays.turn t)))⟩
