import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaMinimaxFrontier
import AFTD.Kb.GameTheoryEconomics.MixedMannaPrescribedAgentMinimax
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations

/-!
# ef1_po_mixed_manna_three_of_minimax

Topic: fair_division   Node: 2248618e7ce9

Provenance: helper lemma. IN-3298. Step toward ef1_po_mixed_manna_three_agents, OP-13, arXiv:1807.10684. Uses the opposite-failure crossing from mixed_manna_opposite_violations.

Fix an item count m. Suppose that for every common-sign profile with no feasible nonnegative utility triple, the highest stage for agent 2 has an EF1 representative. A stage is Pareto efficient, attains at least agent 2’s minimax share, and has no failures except possibly from 2. At a stage each of 0 and 1 strictly exceeds its own utility at every failure of that agent toward the other with agent 2 receiving at least its utility at the stage. Then all three-agent additive real profiles on m items admit a complete EF1 and Pareto efficient allocation.
-/

namespace MannaGuarantee
open MannaBoundary MannaCycle MannaSplit MixedManna Finset
variable {m : ℕ}

def stage (v : Profile m) (A : Assignment m) : Prop :=
  efficient v A ∧ live v 2 0 1 (own v 2 A) A ∧
  (∃ D, ∀ l, value v D 2 l ≤ own v 2 A) ∧ (∀ x y, fails v A x y → x = 2)

def ascent (m : ℕ) : Prop :=
  ∀ v : Profile m, same v → (¬ ∃ D, ∀ i, 0 ≤ own v i D) →
    ∀ A, stage v A → (∀ B, stage v B → own v 2 B ≤ own v 2 A) →
      ∃ B, stage v B ∧ own v 2 B = own v 2 A ∧ fair v B

theorem start (v : Profile m) (hs : same v) : ∃ A, stage v A := by
  obtain ⟨t,h,D,d⟩ := minimum v 2
  obtain ⟨⟨B,b⟩,s⟩ := mixed_manna_minimax_frontier m v hs 2 0 1
    (by decide) (by decide) (by decide) t h
  have u := b.1.1
  exact ⟨B,b.2.1,⟨le_rfl,fun A a f => b.1.2.1 A (u.trans a) f,
    fun A a f => b.1.2.2 A (u.trans a) f⟩,⟨D,fun i => (d i).trans u⟩,s _ b⟩
end MannaGuarantee

open MannaGuarantee MannaBoundary MannaSplit MixedManna Finset

theorem ef1_po_mixed_manna_three_of_minimax (m : ℕ) (h : MannaGuarantee.ascent m)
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
  obtain ⟨A,a,top⟩ := chooseMax (stage u) (own u 2) (MannaGuarantee.start u hs)
  obtain ⟨B,b,_,f⟩ := h u hs nn A a top
  exact ⟨B,f,b.1⟩
