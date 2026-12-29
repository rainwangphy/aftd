import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# ef1_po_mixed_manna_three_of_minimax_choice

Topic: fair_division   Node: 7de5522eaf66

Provenance: helper lemma. IN-3298. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Uses the opposite-failure crossing from mixed_manna_opposite_violations. IN-3314 resumes this construction.

Fix the number m of items. Suppose that for every common-sign three-agent profile on m items with no feasible nonnegative triple, some relabeling makes the highest stage of the designated agent fair at least once. Stages are those of ef1_po_mixed_manna_three_of_minimax. Then every signed additive three-agent profile on m items admits a Pareto optimal EF1 allocation. An EF1 comparison permits deletion of one item in total. A stage for a designated agent is Pareto efficient, gives that agent at least its minimax share and has failures only from that agent. Each other agent strictly beats its own utility at every failure toward the remaining one with the designated agent at least as well off as at the stage. A highest stage maximizes the utility of the designated agent among stages.
-/

namespace MannaGuarantee
open MannaBoundary MannaCycle MannaSplit MixedManna Finset

def chooseRole (m : ℕ) : Prop :=
  ∀ v : Profile m, same v → (¬ ∃ D, ∀ i, 0 ≤ own v i D) →
    ∃ e : Equiv.Perm (Fin 3), let w := fun i => v (e i);
    ∀ A, stage w A → (∀ B, stage w B → own w 2 B ≤ own w 2 A) →
      ∃ B, stage w B ∧ own w 2 B = own w 2 A ∧ fair w B
end MannaGuarantee
open MannaGuarantee MannaBoundary MannaSplit MixedManna Finset

theorem ef1_po_mixed_manna_three_of_minimax_choice (m : ℕ) (h : MannaGuarantee.chooseRole m)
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
  have hs := MannaUnify.clip_sign v
  obtain ⟨e,g⟩ := h u hs nn
  let w := fun i => u (e i)
  have sw : MannaCycle.same w := by
    obtain ⟨s,d⟩ := hs
    exact ⟨s,fun i x => d (e i) x⟩
  obtain ⟨A,a,top⟩ := chooseMax (stage w) (own w 2) (MannaGuarantee.start w sw)
  obtain ⟨B,b,_,f⟩ := g A a top
  by_contra hn
  apply MannaMesh.pull_elusive u (fun _ => 1) e (by simp) hn
  have he : MannaMesh.rescale u (fun _ => 1) e = w := by
    funext i x
    simp [MannaMesh.rescale,w]
  rw [he]
  exact ⟨B,f,b.1⟩
