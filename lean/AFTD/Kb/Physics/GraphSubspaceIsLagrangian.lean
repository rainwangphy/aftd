import AFTD.Prelude
import AFTD.Kb.Physics.IsSymplecticTotallyIsotropic
import AFTD.Kb.Physics.LagrangianSubspaces
import AFTD.Kb.Physics.GraphSubspace
import AFTD.Kb.Physics.SymplecticForm

/-!
# graph_subspace_is_lagrangian

Topic: quantum_mechanics   Node: 779885e2d83d

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III.2, Eq. (18)

For any prime p, dimension N, and symmetric matrix Γ : Matrix (Fin N) (Fin N) (ZMod p), the graph subspace graph_subspace p N Γ belongs to lagrangian_subspaces p N.
-/

lemma graph_subspace_is_lagrangian_vecMul_eq_mulVec_of_isSymm {n α : Type*} [Fintype n] [CommSemiring α]
    (A : Matrix n n α) (hA : A.IsSymm) (x : n → α) :
    Matrix.vecMul x A = Matrix.mulVec A x := by
  ext i
  rw [Matrix.vecMul_apply_eq_sum, Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  congr 1
  exact hA.apply i j

/-- Every graph state subspace associated to a symmetric matrix is a Lagrangian subspace. -/
theorem graph_subspace_is_lagrangian (p N : ℕ) [Fact p.Prime]
    (Γ : Matrix (Fin N) (Fin N) (ZMod p)) (hΓ : Γ.IsSymm) :
    graph_subspace p N Γ ∈ lagrangian_subspaces p N := by
  have hinj : Function.Injective (LinearMap.prod (LinearMap.id : (Fin N → ZMod p) →ₗ[ZMod p] (Fin N → ZMod p)) (Matrix.toLin' Γ)) := by
    intro x y h
    have h1 : (LinearMap.prod LinearMap.id (Matrix.toLin' Γ) x).1 = (LinearMap.prod LinearMap.id (Matrix.toLin' Γ) y).1 := by
      rw [h]
    exact h1
  unfold lagrangian_subspaces
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · change Module.finrank (ZMod p) (LinearMap.range (LinearMap.prod LinearMap.id (Matrix.toLin' Γ))) = N
    rw [LinearMap.finrank_range_of_inj hinj]
    exact Module.finrank_fin_fun (ZMod p)
  · intro u hu v hv
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hu
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hv
    change symplectic_form p N (x, Matrix.toLin' Γ x) (y, Matrix.toLin' Γ y) = 0
    unfold symplectic_form
    dsimp
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    change dotProduct x (Matrix.mulVec Γ y) = dotProduct (Matrix.mulVec Γ x) y
    rw [dotProduct_comm (Matrix.mulVec Γ x) y]
    rw [Matrix.dotProduct_mulVec]
    rw [graph_subspace_is_lagrangian_vecMul_eq_mulVec_of_isSymm Γ hΓ]
    exact dotProduct_comm (Matrix.mulVec Γ x) y
