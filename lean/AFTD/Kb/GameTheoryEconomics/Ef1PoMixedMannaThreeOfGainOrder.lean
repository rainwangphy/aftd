import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfStageTriangle
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# ef1_po_mixed_manna_three_of_gain_order

Topic: fair_division   Node: 65e1b5512214

Provenance: helper lemma. IN-3546, OP-13. A new sufficient condition for ef1_po_mixed_manna_three_agents. Compare arXiv:1807.10684 section 4, where an ordered list of transfers works for two agents. The obstruction to fractional efficiency in arXiv:2607.17811 Theorem 4.3 permits integral improvements. The earlier mixed_manna_transfer_cycle motivates allowing the third agent to gain.

Fix the number of items. Suppose that for every three-agent profile with weakly common item signs and no allocation giving everyone nonnegative utility, one can choose moves as in mixed_manna_gain_order_iff such that every nonempty subset gains some threshold with no loss of that threshold. Then all three-agent additive real profiles on this many items admit an EF1 Pareto-efficient allocation.
-/

open Finset MannaBoundary MannaSplit MixedManna MannaGain

theorem ef1_po_mixed_manna_three_of_gain_order (m : ℕ)
    (h : ∀ v : Fin 3 → Fin m → ℝ, MannaCycle.same v →
      (¬ ∃ D, ∀ i, 0 ≤ own v i D) → selectable v)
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
  classical
  obtain ⟨qs,s⟩ := (mixed_manna_gain_order_iff u).mp (h u hs nn)
  obtain ⟨E,e,_⟩ := MixedManna.improve u (fun _ => (0 : Fin 3))
  let S := univ.filter (efficient u)
  obtain ⟨A,a,w⟩ := MannaGain.top (v:=u) qs S ⟨E,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  refine ⟨A,?_,(mem_filter.mp a).2⟩
  by_contra no
  obtain ⟨B,b,g⟩ := s A ⟨(mem_filter.mp a).2,no⟩
  exact w B (mem_filter.mpr ⟨mem_univ _,b.1⟩) g
