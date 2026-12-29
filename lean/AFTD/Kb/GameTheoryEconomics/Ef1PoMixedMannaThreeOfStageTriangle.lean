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
# ef1_po_mixed_manna_three_of_stage_triangle

Topic: fair_division   Node: 3847f17fa37d

Provenance: helper lemma. IN-3334. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Extend the projected frontier of mixed_manna_minimax_frontier and the opposite-failure crossing in mixed_manna_opposite_violations to failures witnessed at other allocations.

Use complete allocations of m indivisible items to three agents with additive real valuations. Write U_i for the utility of the bundle held by i. Failure of EF1 from i toward j means strict envy even after deleting at most one item in total from the two bundles. Assume each item has weakly common signs. For three distinct agents a,b,c, a stage for a is a Pareto efficient assignment C giving a at least its minimax share and allowing EF1 failures only from a. For every allocation W with U_a(W) at least U_a(C) and a failure b toward c it requires U_b(W) strictly less than U_b(C), and similarly with b,c reversed. The minimax share is the minimum over all partitions of the maximum value of a part in the agent’s row. Use the following additional two conditions to define a ready stage for a. A terminal record from b toward a consists of a qualified failure b toward a at X and a strict endpoint E with a failure c toward b, using MannaSweep.qual and MannaSweep.endpoint. For each such record and each allocation W failing c toward a with U_b(W)>U_b(X), require U_c(C)>U_c(W). Also require the condition with b,c exchanged. A maximal ready stage maximizes the designated agent’s own utility among ready stages. Suppose for this fixed m the following implication holds. For every profile with no assignment giving every agent nonnegative utility and every triple of distinct agents i,j,k, there are no three maximal ready stages for i,j,k respectively failing i toward j, j toward k, k toward i. Then for any three signed additive real rows on m items, there exists a complete EF1 and Pareto efficient allocation.
-/

namespace MannaTrack
open MannaBoundary MannaSplit MannaGuarantee MannaSweep MannaLink MixedManna
variable {m : ℕ} {v : Profile m} {i j k : Fin 3} {A B C : Assignment m}

def triangle (v : Profile m) (i j k : Fin 3) : Prop :=
  ∃ A B C, maximal v i j k A ∧ fails v A i j ∧
    maximal v j k i B ∧ fails v B j k ∧ maximal v k i j C ∧ fails v C k i

def resolves (m : ℕ) : Prop :=
  ∀ v : Profile m, MannaCycle.same v → (¬ ∃ D, ∀ i, 0 ≤ own v i D) →
    ∀ i j k, i ≠ j → j ≠ k → k ≠ i → ¬ triangle v i j k

theorem alternatives (hn : ¬ ∃ D, fair v D ∧ efficient v D)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (a : maximal v i j k A) :
    fails v A i j ∨ fails v A i k := by
  have g : ¬ fair v A := fun h => hn ⟨A,h,a.1.1.1⟩
  unfold fair at g
  push Not at g
  obtain ⟨x,y,p,q⟩ := g
  have f : fails v A x y := ⟨p,q⟩
  have e := a.1.1.2.2.2 x y f
  subst x
  rcases MannaGuards.cover i j k y ij jk ki with rfl|rfl|rfl
  · exact ((lt_irrefl _) f.1).elim
  · exact Or.inl f
  · exact Or.inr f

theorem rotate (hs : MannaCycle.same v) (hn : ¬ ∃ D, fair v D ∧ efficient v D)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : maximal v i j k A) (f : fails v A i j) : triangle v i j k := by
  obtain ⟨B,b⟩ := existsMax hs jk ki ij
  obtain ⟨C,c⟩ := existsMax hs ki ij jk
  have g := (alternatives hn jk ki ij b).resolve_right (exclusion hs ij jk ki a f b)
  exact ⟨A,B,C,a,f,b,g,c,
    (alternatives hn ki ij jk c).resolve_right (exclusion hs jk ki ij b g c)⟩

end MannaTrack

open Finset MannaTrack MannaBoundary MannaSplit MixedManna

theorem ef1_po_mixed_manna_three_of_stage_triangle (m : ℕ) (h : MannaTrack.resolves m)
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
  · exact h u hs nn 0 1 2 (by decide) (by decide) (by decide)
      (MannaTrack.rotate hs hn (by decide) (by decide) (by decide) a f)
  · exact h u hs nn 0 2 1 (by decide) (by decide) (by decide)
      (MannaTrack.rotate hs hn (by decide) (by decide) (by decide) a.swap f)
