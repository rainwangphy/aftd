import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOwnerOrderTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaTwoOrderings
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# ef1_po_mixed_manna_intersecting_reversals

Topic: fair_division   Node: 01d97bcc57e0

Provenance: original. Related work: IN-3334, OP-13, arXiv:1807.10684. Continue from ef1_po_mixed_manna_two_orderings by changing one row at a time. A counterexample needs two disjoint failures of the bundle test in every ordered direction. Experiments 90547 and 90558 examine another use of the transfer with two synthetic identical rows.

For two additive real rows u and v, a bundle S passes the comparison test if for every bundle T, v(S) ≤ v(T) implies u(S) ≤ u(T), and v(S) < v(T) implies u(S) < u(T). Consider three agents with arbitrary additive real rows on m items and two distinct agents i and j. Suppose for every two disjoint bundles S and T at least one of S and T passes the comparison test for rows i and j in that order. Then a complete Pareto efficient EF1 allocation exists, where each comparison may delete at most one item in total from either of the two bundles.
-/

namespace MannaOrder
open MannaMesh MannaSplit MannaBoundary MannaPriority Finset MixedManna
variable {m : ℕ} {i j : Fin 3}
set_option maxHeartbeats 900000

def meets (u v : Fin m → ℝ) : Prop :=
  ∀ S T : Finset (Fin m), Disjoint S T → keeps u v S ∨ keeps u v T

theorem permute {u : Profile m} (p : Equiv.Perm (Fin 3)) (sync : ∀ i, u (p i) = u i)
    {A : Assignment m} (f : fair u A) (e : efficient u A) :
    fair u (pull p A) ∧ efficient u (pull p A) := by
  have back (a : Fin 3) : u (p.symm a) = u a := by simpa using (sync (p.symm a)).symm
  constructor
  · intro a b
    simpa only [value,pull_set,sync] using f (p a) (p b)
  rintro ⟨B,w,a,g⟩
  apply e
  refine ⟨pull p.symm B,?_,p a,?_⟩
  · intro b
    simpa only [value,pull_set,Equiv.apply_symm_apply,back] using w (p.symm b)
  simpa only [value,pull_set,Equiv.symm_apply_apply,sync] using g

theorem chooseSide (v : Profile m) (ne : i ≠ j) (h : meets (v i) (v j)) :
    ∃ A, fair v A ∧ efficient v A := by
  let u := Function.update v j (v i)
  have ij : u i = u j := by simp [u,ne]
  obtain ⟨A,f,e⟩ := ef1_po_mixed_manna_two_orderings m u i j ne (by simp [ij])
  have useit (B : Assignment m) (fb : fair u B) (eb : efficient u B)
      (r : keeps (v i) (v j) (allocation_bundle B j)) :
      ∃ C, fair v C ∧ efficient v C := by
    refine ⟨B,mixed_manna_owner_order_transfer u v B ?_ fb eb⟩
    intro k
    by_cases eq : k = j
    · subst k
      simpa only [u,Function.update_self] using r
    simpa only [u,Function.update_of_ne eq] using self (v k) (allocation_bundle B k)
  have dis : Disjoint (allocation_bundle A i) (allocation_bundle A j) := by
    apply disjoint_left.mpr
    exact fun x a b => ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  rcases h _ _ dis with a|a
  · have eq (k : Fin 3) : u (Equiv.swap i j k) = u k := by
      by_cases ki : k = i
      · subst k; simp [ij]
      by_cases kj : k = j
      · subst k; simp [ij]
      rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    have b := permute _ eq f e
    apply useit _ b.1 b.2
    simpa only [pull_set,Equiv.swap_apply_right] using a
  exact useit _ f e a

end MannaOrder

open MannaOrder MixedManna

theorem ef1_po_mixed_manna_intersecting_reversals (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (i j : Fin 3) (ne : i ≠ j)
    (h : ∀ S T : Finset (Fin m), Disjoint S T →
      keeps (v i) (v j) S ∨ keeps (v i) (v j) T) :
    ∃ A, fair v A ∧ efficient v A := by
  exact chooseSide v ne h
