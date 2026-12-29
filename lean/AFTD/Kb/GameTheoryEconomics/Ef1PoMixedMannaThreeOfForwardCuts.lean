import AFTD.Prelude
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
# ef1_po_mixed_manna_three_of_forward_cuts

Topic: fair_division   Node: 560cb7bbd8f2

Provenance: helper lemma. IN-3423, OP-13, arXiv:1807.10684. A step in the maximal ready triangle argument for ef1_po_mixed_manna_three_agents, using mixed_manna_no_reverse_stages, mixed_manna_opposite_violations and mixed_manna_minimax_frontier.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Assume the following hypothesis at m for every weak common sign profile with no allocation giving all three agents nonnegative utility. For any cyclic triangle of failures at maximal ready stages, there is an assignment D satisfying the following two requirements in each cyclic order i,j,k. Its J clears every j bound from terminal k to i records. At every failure k toward i whose J is at least J(D), K is strictly less than K(D). All failures count even at inefficient assignments. Under this hypothesis, for arbitrary real valuations on m items there exists an allocation which is EF1 and Pareto efficient.
-/

namespace MannaTurn
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MannaLink MannaTrack MannaShield MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C D E P : Assignment m}
set_option maxHeartbeats 1400000

def clear (v : Profile m) (i j k : Fin 3) (D : Assignment m) :=
  holds v i k j D ∧ safeAt v D k i j

def around (v : Profile m) (i j k : Fin 3) :=
  ∃ D, clear v i j k D ∧ clear v j k i D ∧ clear v k i j D

def test (m : ℕ) :=
  ∀ v : Profile m, MannaCycle.same v → (¬ ∃ D, ∀ i, 0 ≤ own v i D) →
    ∀ i j k, i ≠ j → j ≠ k → k ≠ i → triangle v i j k → around v i j k

lemma other (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (hn : ¬ ∃ W, fair v W ∧ efficient v W)
    (a : maximal v i j k A) (f : fails v A i j)
    (d : clear v i j k D) (t : holds v j i k D) :
    safeAt v D j i k := by
  obtain ⟨E,e⟩ := MannaTrack.result hs ij jk ki a f
  intro W g w
  by_contra! h
  have q : qual v j i k W :=
    ⟨w,fun X x l => (d.2 X (h.trans l.le) x).trans_le g⟩
  obtain ⟨R,ri,rj,rk⟩ := MannaCycle.crossing v hs i j k ij jk ki A W f w
  have r : region v i j k A R := ⟨ri,fun X x l =>
    (lt_min (e.1.2 X x l) ((t A E e X x l).trans_le g)).trans_le rk⟩
  have b : qual v k i j E := ⟨e.2.2,fun X x l => above hs ij jk ki e.1 e.2.1 X x l.le⟩
  exact hn (mixed_manna_incoming_switch m v hs i j k ij jk ki W E q b
    (rj.trans_le (e.2.1.2.2 R r).1)
    (fun X Y t L u l => (d.1 X Y t L u l).trans_le h)
    (reverseHold hs ij jk ki a.1.2.1 f e.2.1))

lemma solve (hs : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : triangle v i j k) (r : around v i j k) :
    ∃ P, fair v P ∧ efficient v P := by
  by_contra hn
  obtain ⟨A,B,C,a,f,b,g,c,h⟩ := a
  obtain ⟨D,d,e,t⟩ := r
  have backJ := other hs ij jk ki hn a f d e.1
  have backK := other hs jk ki ij hn b g e t.1
  have backI := other hs ki ij jk hn c h t d.1
  obtain ⟨P,p,u⟩ := improve v D
  have never {x y z} (s : safeAt v D x y z) (w : fails v P x y) : False :=
    (s P (u z) w).not_ge (u x)
  apply hn
  refine ⟨P,?_,p⟩
  intro x y
  by_contra! bad
  have w : fails v P x y := bad
  have xy : x ≠ y := by rintro rfl; exact lt_irrefl _ w.1
  rcases MannaGuards.cover i j k x ij jk ki with l|l|l <;> subst x
  · rcases MannaGuards.cover i j k y ij jk ki with l|l|l <;> subst y
    · exact xy rfl
    · exact never e.2 w
    · exact never backI w
  · rcases MannaGuards.cover i j k y ij jk ki with l|l|l <;> subst y
    · exact never backJ w
    · exact xy rfl
    · exact never t.2 w
  · rcases MannaGuards.cover i j k y ij jk ki with l|l|l <;> subst y
    · exact never d.2 w
    · exact never backK w
    · exact xy rfl

end MannaTurn

open Finset MannaTrack MannaBoundary MannaSplit MixedManna

theorem ef1_po_mixed_manna_three_of_forward_cuts (m : ℕ) (h : MannaTurn.test m)
    (v : Fin 3 → Fin m → ℝ) : ∃ A, MixedManna.fair v A ∧ MixedManna.efficient v A := by
  let u := MannaUnify.clip v
  suffices e : ∃ A, fair u A ∧ efficient u A by
    obtain ⟨A,f,p⟩ := e
    exact ⟨A,MannaUnify.lower v A f p⟩
  by_cases nn : ∃ D, ∀ i, 0 ≤ own u i D
  · obtain ⟨a,_,hf,hp⟩ := ef1_po_mixed_manna_nonnegative u nn
    refine ⟨a,?_,hp⟩
    intro i j
    by_cases hij : i = j
    · subst j; exact Or.inl le_rfl
    rcases hf i j with g|⟨x,hx,he⟩
    · exact Or.inl g
    have hx' : x ∉ allocation_bundle a i :=
      fun hxi => hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hx).2)
    exact Or.inr ⟨x,mem_union_right _ hx,by rwa [erase_eq_of_notMem hx']⟩
  have hs : MannaCycle.same u := MannaUnify.clip_sign v
  obtain ⟨A,a⟩ := MannaTrack.existsMax (i:=0) (j:=1) (k:=2) hs (by decide) (by decide) (by decide)
  by_contra hn
  rcases MannaTrack.alternatives hn (by decide) (by decide) (by decide) a with f|f
  · have t := MannaTrack.rotate hs hn (by decide) (by decide) (by decide) a f
    exact hn (MannaTurn.solve hs (by decide) (by decide) (by decide) t
      (h u hs nn 0 1 2 (by decide) (by decide) (by decide) t))
  · have t := MannaTrack.rotate hs hn (by decide) (by decide) (by decide) a.swap f
    exact hn (MannaTurn.solve hs (by decide) (by decide) (by decide) t
      (h u hs nn 0 2 1 (by decide) (by decide) (by decide) t))
