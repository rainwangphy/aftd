import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# transversal_poisson_core_subset_expansion

Topic: combinatorics   Node: fb1bcea56d86

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

The Poisson-marked core weight is an explicit sum over subsets of the core rows. Each summand uses the visible union size and the Boolean-lattice inversion coefficient of the corresponding unmarked weight.
-/

open Finset
namespace TransversalCoreProfile
open scoped Classical
variable {I V : Type*} [DecidableEq I] [DecidableEq V]
noncomputable def coefficient (v : Finset I → ℝ) (J : Finset I) : ℝ :=
  v J - ∑ T ∈ J.ssubsets.attach, coefficient v T.val
termination_by J.card
decreasing_by exact card_lt_card (mem_ssubsets.mp T.property)

theorem expansion (v : Finset I → ℝ) (J : Finset I) :
    ∑ T ∈ J.powerset, coefficient v T = v J := by
  have parts : J.powerset = insert J J.ssubsets := by
    simp [Finset.ssubsets,mem_powerset_self]
  have non : J∉J.ssubsets := by simp
  rw [parts,sum_insert non,coefficient]
  rw [←Finset.sum_attach J.ssubsets (coefficient v)]
  ring

theorem missed_expansion (I₀ : Finset I) (A : I → Finset V) (v : Finset I → ℝ) (Q : Finset V) :
    v (I₀.filter (fun i => Disjoint Q (A i))) =
    ∑ T∈I₀.powerset,(if Disjoint Q (T.biUnion A) then (1:ℝ) else 0)*coefficient v T := by
  classical
  let U := I₀.filter (fun i => Disjoint Q (A i))
  have eq : U.powerset = I₀.powerset.filter (fun T => Disjoint Q (T.biUnion A)) := by
    ext T; simp only [mem_powerset,mem_filter,disjoint_biUnion_right]
    constructor
    · intro ht; exact ⟨ht.trans (filter_subset ..),fun i hi => (mem_filter.mp (ht hi)).2⟩
    · intro h i hi; exact mem_filter.mpr ⟨h.1 hi,h.2 i hi⟩
  change v U = _
  rw [←expansion v U,eq,sum_filter]
  apply sum_congr rfl; intro T _; split <;> simp_all

theorem probability_formula [Fintype V] (q : ℝ) (D : Finset V) (I₀ : Finset I) (A : I → Finset V)
    (v : Finset I → ℝ) :
    TransversalBernoulli.avg q D (fun Q => v (I₀.filter (fun i => Disjoint Q (A i)))) =
      ∑ T∈I₀.powerset, (1-q)^(D ∩ T.biUnion A).card * coefficient v T := by
  simp_rw [missed_expansion I₀ A v]
  rw [TransversalBernoulli.add_sum]
  apply sum_congr rfl; intro T _
  rw [TransversalBernoulli.scalar,TransversalBernoulli.avoid]

theorem poisson_formula [Fintype V] (s : ℕ) (F : Finset (Finset V)) (D : Finset V) :
    poisson_leaf_core_objective s F D = ∑ T ∈ F.powerset,
      Real.exp (-(((D ∩ T.biUnion id).card : ℝ)/s)) *
        coefficient (fun S => uniform_minimal_transversal_weight s (S.image (fun E => E \ D))) T := by
  classical
  let K := TransversalLeaf.visible F D
  let u := Real.exp (-(1/(s:ℝ)))
  let v (S : Finset (Finset V)) := uniform_minimal_transversal_weight s (S.image (fun E => E \ D))
  have eq : poisson_leaf_core_objective s F D =
      TransversalBernoulli.avg (1-u) K (fun Q => v (F.filter (fun E => Disjoint Q E))) := by
    unfold poisson_leaf_core_objective TransversalLeaf.marking TransversalBernoulli.avg
    simp only [sub_sub_cancel]
    apply sum_congr rfl; intro Q _
    have fil : F.filter (fun E => Disjoint E Q) = F.filter (fun E => Disjoint Q E) := by
      ext E; simp only [mem_filter,disjoint_comm]
    simp only [TransversalLeaf.value,TransversalLeaf.residual,fil,v,K,u]
  rw [eq]
  have expansion_ := probability_formula (1-u) K F id v
  simp only [id_eq,sub_sub_cancel] at expansion_
  refine expansion_.trans ?_
  apply sum_congr rfl; intro T ht
  congr 1
  have subset : T.biUnion id ⊆ F.biUnion id := by
    intro x hx; obtain ⟨E,e,xe⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨E,mem_powerset.mp ht e,xe⟩
  have cut : K ∩ T.biUnion id = D ∩ T.biUnion id := by
    ext x; simp only [K,TransversalLeaf.visible,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,subset h.2⟩,h.2⟩⟩
  rw [cut]; dsimp only [u]; rw [←Real.exp_nat_mul]; congr 1; ring
end TransversalCoreProfile

open TransversalCoreProfile Finset in
open scoped Classical in
theorem transversal_poisson_core_subset_expansion {V : Type*} [DecidableEq V] [Fintype V] (s : ℕ) (F : Finset (Finset V)) (D : Finset V) :
    poisson_leaf_core_objective s F D = ∑ T ∈ F.powerset,
      Real.exp (-(((D ∩ T.biUnion id).card : ℝ)/s)) *
        coefficient (fun S => uniform_minimal_transversal_weight s (S.image (fun E => E \ D))) T := by
  exact TransversalCoreProfile.poisson_formula s F D
