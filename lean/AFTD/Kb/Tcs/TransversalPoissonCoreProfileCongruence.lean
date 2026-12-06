import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalPoissonCoreSubsetExpansion
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# transversal_poisson_core_profile_congruence

Topic: combinatorics   Node: a3f23cbf33df

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Two indexed cores have the same marked objective if every visible union has equal normalized size and the unmarked residual subfamily weights coincide. Repeated rows and different ground spaces or uniformities are permitted.
-/

open Finset
namespace TransversalCoreProfile
open scoped Classical
variable {I V W : Type*} [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
theorem indexed_formula (s : ℕ) (J : Finset I) (A : I → Finset V) (D : Finset V) :
    poisson_leaf_core_objective s (J.image A) D = ∑ T∈J.powerset,
      Real.exp (-(((D ∩ T.biUnion A).card:ℝ)/s)) *
      coefficient (fun U => uniform_minimal_transversal_weight s (U.image (fun i => A i \ D))) T := by
  classical
  let K := TransversalLeaf.visible (J.image A) D
  let u := Real.exp (-(1/(s:ℝ)))
  let v (U : Finset I) := uniform_minimal_transversal_weight s (U.image (fun i => A i \ D))
  have eq : poisson_leaf_core_objective s (J.image A) D =
      TransversalBernoulli.avg (1-u) K (fun Q => v (J.filter (fun i => Disjoint Q (A i)))) := by
    unfold poisson_leaf_core_objective TransversalLeaf.marking TransversalBernoulli.avg
    simp only [sub_sub_cancel]
    apply sum_congr rfl; intro Q _
    have fil : (J.image A).filter (fun E => Disjoint E Q) = (J.filter (fun i => Disjoint Q (A i))).image A := by
      ext E; simp only [mem_filter,mem_image]; constructor
      · rintro ⟨⟨i,hi,rfl⟩,d⟩; exact ⟨i,⟨hi,d.symm⟩,rfl⟩
      · rintro ⟨i,⟨hi,d⟩,rfl⟩; exact ⟨⟨i,hi,rfl⟩,d.symm⟩
    simp only [TransversalLeaf.value,TransversalLeaf.residual,fil,image_image,v,K,u,Function.comp_def]
  rw [eq]
  have e := probability_formula (1-u) K J A v
  simp only [sub_sub_cancel] at e
  refine e.trans ?_; apply sum_congr rfl; intro T ht; congr 1
  have subset : T.biUnion A ⊆ (J.image A).biUnion id := by
    intro x hx; obtain ⟨i,ii,xi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨A i,mem_image_of_mem _ (mem_powerset.mp ht ii),xi⟩
  have cut : K ∩ T.biUnion A = D ∩ T.biUnion A := by
    ext x; simp only [K,TransversalLeaf.visible,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,subset h.2⟩,h.2⟩⟩
  rw [cut]; dsimp only [u]; rw [←Real.exp_nat_mul]; congr 1; ring
theorem profile_congr (r s : ℕ) (J : Finset I) (A : I → Finset V) (B : I → Finset W) (D : Finset V) (H : Finset W)
    (mass : ∀ T ⊆ J, ((D∩T.biUnion A).card:ℝ)/r=((H∩T.biUnion B).card:ℝ)/s)
    (ordinary : ∀ U : Finset I, uniform_minimal_transversal_weight r (U.image (fun i => A i \ D)) =
       uniform_minimal_transversal_weight s (U.image (fun i => B i \ H))) :
    poisson_leaf_core_objective r (J.image A) D=poisson_leaf_core_objective s (J.image B) H := by
  rw [indexed_formula,indexed_formula]; apply sum_congr rfl; intro T ht
  rw [mass T (mem_powerset.mp ht),funext ordinary]
end TransversalCoreProfile

open TransversalCoreProfile Finset in
open scoped Classical in
theorem transversal_poisson_core_profile_congruence {I V W : Type*} [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] (r s : ℕ) (J : Finset I) (A : I → Finset V) (B : I → Finset W) (D : Finset V) (H : Finset W)
    (mass : ∀ T ⊆ J, ((D∩T.biUnion A).card:ℝ)/r=((H∩T.biUnion B).card:ℝ)/s)
    (ordinary : ∀ U : Finset I, uniform_minimal_transversal_weight r (U.image (fun i => A i \ D)) =
       uniform_minimal_transversal_weight s (U.image (fun i => B i \ H))) :
    poisson_leaf_core_objective r (J.image A) D=poisson_leaf_core_objective s (J.image B) H := by
  exact TransversalCoreProfile.profile_congr r s J A B D H mass ordinary
