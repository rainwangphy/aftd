import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_owner_order_transfer

Topic: fair_division   Node: 1edc366827b4

Provenance: helper lemma. IN-3334, OP-13, arXiv:1807.10684. Continue from ef1_po_mixed_manna_two_orderings by changing one row at a time. A counterexample needs two disjoint failures of the bundle test in every ordered direction. Experiments 90547 and 90558 examine another use of the transfer with two synthetic identical rows.

For two additive real rows u and v, a bundle S passes the comparison test if for every bundle T, v(S) ≤ v(T) implies u(S) ≤ u(T), and v(S) < v(T) implies u(S) < u(T). Consider any type of agents and any finite type of items with decidable equality. Given two profiles u and v of additive real valuations, suppose a complete allocation A is Pareto efficient and EF1 under u, where EF1 permits deleting at most one item in total from the two compared bundles. Suppose for each agent its own bundle at A passes the comparison test for that agent’s rows in u and v respectively. Then A is EF1 and Pareto efficient under v.
-/

namespace MannaOrder
open Finset MixedManna
variable {M N : Type} [Fintype M] [DecidableEq M] [DecidableEq N]

def keeps (u v : M → ℝ) (S : Finset M) : Prop :=
  ∀ T : Finset M, ((∑ t ∈ S, v t) ≤ ∑ t ∈ T, v t → (∑ t ∈ S, u t) ≤ ∑ t ∈ T, u t) ∧
    ((∑ t ∈ S, v t) < ∑ t ∈ T, v t → (∑ t ∈ S, u t) < ∑ t ∈ T, u t)

theorem self (v : M → ℝ) (S : Finset M) : keeps v v S :=
  fun _ => ⟨id,id⟩

theorem erased {S T : Finset M} {u v : M → ℝ} (h : keeps u v S) (x : M)
    (le : (∑ t ∈ T.erase x, u t) ≤ ∑ t ∈ S.erase x, u t) :
    (∑ t ∈ T.erase x, v t) ≤ ∑ t ∈ S.erase x, v t := by
  by_contra! lt
  by_cases hx : x ∈ S
  · have step : (∑ t ∈ S, v t) < ∑ t ∈ insert x (T.erase x), v t := by
      rw [← add_sum_erase S v hx, sum_insert (notMem_erase x T)]
      exact add_lt_add_right lt _
    have z := (h _).2 step
    rw [← add_sum_erase S u hx, sum_insert (notMem_erase x T)] at z
    exact z.not_ge (add_le_add_right le _)
  rw [erase_eq_of_notMem hx] at le lt
  exact ((h _).2 lt).not_ge le

end MannaOrder

open MannaOrder MixedManna

theorem mixed_manna_owner_order_transfer {M N : Type} [Fintype M] [DecidableEq M]
    [DecidableEq N] (u v : N → M → ℝ) (A : M → N)
    (h : ∀ i, keeps (u i) (v i) (allocation_bundle A i))
    (f : fair u A) (e : efficient u A) : fair v A ∧ efficient v A := by
  constructor
  · intro i j
    rcases f i j with le | ⟨x,hx,le⟩
    · exact Or.inl (le_of_not_gt fun lt => ((h i _).2 lt).not_ge le)
    exact Or.inr ⟨x,hx,erased (h i) x le⟩
  rintro ⟨B,w,i,s⟩
  exact e ⟨B,fun j => (h j _).1 (w j),i,(h i _).2 s⟩
