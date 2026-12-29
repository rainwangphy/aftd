import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaComplaintPath
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaQualifiedEndpoint
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_po_mixed_manna_three_of_blocked_target

Topic: fair_division   Node: 17c48fdf1346

Provenance: helper lemma. IN-3314. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Reuse the opposite-failure crossing and the minimax frontier from mixed_manna_opposite_violations and mixed_manna_minimax_frontier.

Use three real additive rows and complete assignments. A stage for i is Pareto efficient, pays i at least its minimax share (some assignment has every bundle worth at most this amount to i), permits EF1 failures only from i, and meets two strict cutoffs. For each ordered pair j,k of other agents, j must have strictly higher own utility than at every assignment with an EF1 failure from j to k giving i at least its present utility. EF1 allows deleting at most one item in total per comparison. A highest stage for i maximizes i's utility among these stages. For a fixed m suppose the following. Consider any m items with weakly common signs per item and no way to give all three agents nonnegative utility. For every three distinct agents i,j,k, if a highest stage for i fails EF1 from i to j then either some highest stage for i is EF1 or some highest stage for j is EF1. Then for all signed additive real valuations of m items by three agents a complete EF1 and Pareto efficient allocation exists.
-/

namespace MannaLink
open MannaBoundary MannaSplit MixedManna Finset
variable {m : ℕ} {v : Profile m}

def highest (v : Profile m) (i j k : Fin 3) (A : Assignment m) :=
  eligible v i j k A ∧ ∀ D, eligible v i j k D → own v i D ≤ own v i A

def tied (v : Profile m) (i j k : Fin 3) :=
  ∃ A, highest v i j k A ∧ fair v A

def follow (m : ℕ) : Prop :=
  ∀ v : Profile m, MannaCycle.same v → (¬ ∃ D, ∀ i, 0 ≤ own v i D) →
    ∀ (i j k : Fin 3), i ≠ j → j ≠ k → k ≠ i →
      ∀ A, highest v i j k A → fails v A i j → tied v i j k ∨ tied v j k i

lemma highest.swap {i j k : Fin 3} {A : Assignment m} (a : highest v i j k A) :
    highest v i k j A := ⟨MannaLink.swap a.1,fun C c => a.2 C (MannaLink.swap c)⟩

lemma finish {i j k : Fin 3} (a : tied v i j k) : ∃ A, fair v A ∧ efficient v A := by
  obtain ⟨A,b,f⟩ := a
  exact ⟨A,f,b.1.1⟩

lemma rescue (h : follow m) (hs : MannaCycle.same v) (nn : ¬ ∃ D, ∀ i, 0 ≤ own v i D) :
    ∃ A, fair v A ∧ efficient v A := by
  obtain ⟨A,a⟩ := existsHigh (v := v) (i := 0) (j := 1) (k := 2)
    hs (by decide) (by decide) (by decide)
  have high : highest v 0 1 2 A := a
  by_cases good : fair v A
  · exact ⟨A,good,high.1.1⟩
  unfold fair at good
  push Not at good
  obtain ⟨x,y,u,w⟩ := good
  have f : fails v A x y := ⟨u,w⟩
  have eq := high.1.2.2.2 x y f
  subst x
  fin_cases y
  · exact (lt_irrefl _ f.1).elim
  · exact (h v hs nn 0 1 2 (by decide) (by decide) (by decide) A high f).elim finish finish
  · exact (h v hs nn 0 2 1 (by decide) (by decide) (by decide) A high.swap f).elim finish finish

end MannaLink
open MixedManna MannaBoundary MannaSplit Finset

theorem ef1_po_mixed_manna_three_of_blocked_target (m : ℕ) (h : MannaLink.follow m)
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
    rcases hf i j with h|⟨x,hx,he⟩
    · exact Or.inl h
    have hx' : x ∉ allocation_bundle a i :=
      fun hxi => hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hx).2)
    exact Or.inr ⟨x,mem_union_right _ hx,by rwa [erase_eq_of_notMem hx']⟩
  exact MannaLink.rescue h (MannaUnify.clip_sign v) nn
