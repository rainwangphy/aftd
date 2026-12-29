import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriorityPair
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations

/-!
# ef1_po_mixed_manna_two_orderings

Topic: fair_division   Node: 491d754445af

Provenance: original. Related work: OP-13, arXiv:1807.10684 (Theorem 2 covers two agents). Compare arXiv:2402.17173 for chores, arXiv:2612.15762 §7 for two item types, arXiv:2608.20033 for identical rows after scaling, and arXiv:2607.17811 Theorem 4.3 for the stronger fractional efficiency obstruction. IN-3298.

For three agents with arbitrary additive real values on any finite number of indivisible items, suppose two distinct agents induce the same weak order on all bundles, including the same ties. Then a complete Pareto efficient EF1 allocation exists. The remaining agent is unrestricted. Efficiency is among integral assignments. EF1 permits deletion of at most one item in total, from either bundle of the compared pair.
-/

namespace MannaPriority
open MannaBoundary MannaCycle MannaSplit MixedManna Finset
variable {m : ℕ}

theorem twins (v : Profile m) (eq : v 0 = v 1) :
    ∃ A, fair v A ∧ efficient v A := by
  let u := MannaUnify.clip v
  have e : u 0 = u 1 := by funext x; simp only [u,MannaUnify.clip,eq]
  suffices h : ∃ A, fair u A ∧ efficient u A by
    obtain ⟨A,f,p⟩ := h
    exact ⟨A,MannaUnify.lower v A f p⟩
  by_cases neg : ∑ x, u 0 x < 0
  · obtain ⟨A,f,p,_⟩ := mixed_manna_priority_pair m u (MannaUnify.clip_sign v) e neg
    exact ⟨A,f,p⟩
  have nn : ∃ D : Assignment m, ∀ i, 0 ≤ own u i D := by
    refine ⟨fun _ => 0,?_⟩
    intro i
    fin_cases i <;> simp [own,value,allocation_bundle,not_lt.mp neg]
  obtain ⟨a,_,hf,hp⟩ := ef1_po_mixed_manna_nonnegative u nn
  refine ⟨a,?_,hp⟩
  intro i j
  by_cases hij : i = j
  · subst j; exact Or.inl le_rfl
  rcases hf i j with h|⟨x,hx,he⟩
  · exact Or.inl h
  have hx' : x ∉ allocation_bundle a i :=
    fun hxi => hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hx).2)
  exact Or.inr ⟨x,mem_union_right _ hx,by rwa [erase_eq_of_notMem hx']⟩

def agrees (v : Profile m) (i j : Fin 3) : Prop :=
  ∀ S T : Finset (Fin m), ((∑ t ∈ S, v i t) ≤ ∑ t ∈ T, v i t) ↔
    (∑ t ∈ S, v j t) ≤ ∑ t ∈ T, v j t

theorem replaceRow (v : Profile m) (h : agrees v 0 1) :
    ∃ A, fair v A ∧ efficient v A := by
  let u := Function.update v 1 (v 0)
  have ord (i : Fin 3) (S T : Finset (Fin m)) :
      ((∑ t ∈ S, u i t) ≤ ∑ t ∈ T, u i t) ↔
      (∑ t ∈ S, v i t) ≤ ∑ t ∈ T, v i t := by
    by_cases e : i = 1
    · subst i; simpa only [u,Function.update_self] using h S T
    simp only [u,Function.update_of_ne e]
  obtain ⟨A,f,p⟩ := twins u (by simp [u])
  refine ⟨A,?_,?_⟩
  · intro i j
    rcases f i j with l|⟨x,hx,l⟩
    · exact Or.inl ((ord i _ _).mp l)
    exact Or.inr ⟨x,hx,(ord i _ _).mp l⟩
  rintro ⟨B,w,i,r⟩
  exact p ⟨B,fun k => (ord k _ _).mpr (w k),i,lt_of_not_ge fun s =>
    r.not_ge ((ord i _ _).mp s)⟩

theorem reindex (i j : Fin 3) (ne : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 3), e 0 = i ∧ e 1 = j := by
  obtain ⟨k,ik,jk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | decide
  let f : Fin 3 → Fin 3 := ![i,j,k]
  have fi : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [f,ne,ik,jk,ne.symm,ik.symm,jk.symm]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi),rfl,rfl⟩
end MannaPriority

open MannaPriority MannaMesh MixedManna

theorem ef1_po_mixed_manna_two_orderings (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (i j : Fin 3) (ne : i ≠ j)
    (h : ∀ S T : Finset (Fin m), ((∑ t ∈ S, v i t) ≤ ∑ t ∈ T, v i t) ↔
      (∑ t ∈ S, v j t) ≤ ∑ t ∈ T, v j t) :
    ∃ A, MixedManna.fair v A ∧ MixedManna.efficient v A := by
  obtain ⟨e,x,y⟩ := reindex i j ne
  by_contra hn
  apply pull_elusive v (fun _ => 1) e (by simp) hn
  apply MannaPriority.replaceRow
  simpa only [MannaPriority.agrees,rescale,x,y,one_mul] using h
