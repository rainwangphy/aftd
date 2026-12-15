import AFTD.Prelude
import AFTD.Kb.Tcs.ForestLocalTest
import AFTD.Kb.Tcs.ForestGramRankAffine
import AFTD.Kb.Tcs.ForestDiagonalCurvature
import AFTD.Kb.Tcs.ForestIndependentPartition
import AFTD.Kb.Tcs.ForestBlockMatrix
import AFTD.Kb.Tcs.ForestRankAffine
import AFTD.Kb.Tcs.ForestEdgePolynomial
import AFTD.Kb.Tcs.ForestReductionStable
import AFTD.Kb.Tcs.ForestGramPolynomial
import AFTD.Kb.Tcs.ForestDisjointReduction

/-!
# forest_reduction_local

Topic: combinatorics   Node: 6a42dd95d5c8

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Use the first two derivatives of the shifted diagonal polynomial. At the identity this polynomial is t² by the independent partition test. Small symmetric perturbations remain positive definite by diagonalization, so the curvature bound holds.

Under forest_disjoint_reduction W Ψ let F(X) be the value at (−1,−1) of Ψ applied to forest_gram_polynomial W (I+X). There exist real matrix functions G and H satisfying forest_local_test F G H.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

theorem forest_positive_near (X : Matrix (Fin 4) (Fin 4) ℝ) (hx : X.IsSymm) :
    ∀ᶠ t : ℝ in 𝓝 0, ((1 + t • X).map Complex.ofRealHom).PosSemidef := by
  let Y := X.map Complex.ofRealHom
  have hY : Y.IsHermitian := by
    ext i j
    simp [Y,hx.apply i j]
  let U := Unitary.conjStarAlgAut ℂ _ hY.eigenvectorUnitary
  let d := (RCLike.ofReal ∘ hY.eigenvalues : Fin 4 → ℂ)
  have he : Y = U (diagonal d) := hY.spectral_theorem
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < 1 + t * hY.eigenvalues i := by
    apply eventually_all.mpr
    intro i
    exact (show Continuous (fun t : ℝ => 1 + t * hY.eigenvalues i) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  filter_upwards [ht] with t ht
  have eq : (1 + t • X).map Complex.ofRealHom = 1 + (t:ℂ) • Y := by
    ext i j
    simp [Y,Matrix.one_apply,apply_ite]
  rw [eq,he,← map_smul U,← map_one U,← map_add U]
  have hp : ((1 : Matrix (Fin 4) (Fin 4) ℂ) + (t:ℂ) • diagonal d).PosSemidef := by
    rw [← Matrix.diagonal_smul,← Matrix.diagonal_one, Matrix.diagonal_add,
      Matrix.posSemidef_diagonal_iff]
    intro i
    change 0 ≤ (1:ℂ) + (t:ℂ) * (hY.eigenvalues i:ℂ)
    exact_mod_cast (ht i).le
  exact hp.mul_mul_conjTranspose_same (hY.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)

theorem forest_rank_affine_comp {E D : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup D] [Module ℝ D] {p : Matrix (Fin 4) (Fin 4) ℝ → E}
    (hp : forest_rank_affine p) (A : E →ₗ[ℝ] D) :
    forest_rank_affine (fun X => A (p X)) := by
  intro X
  obtain ⟨L,hL⟩ := hp X
  exact ⟨A.comp L,fun u v => by simp only [hL,map_add,LinearMap.comp_apply]⟩

theorem forest_reduction_local {m : ℕ} {W : Matrix (Fin m) (Fin 4) ℂ}
    {Ψ : MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ}
    (h : forest_disjoint_reduction W Ψ) :
    ∃ G H : Matrix (Fin 4) (Fin 4) ℝ → ℝ, forest_local_test
      (fun X => (forest_diagonal_line (Ψ (forest_gram_polynomial W (1+X)))).eval 0) G H := by
  let p := fun X => forest_diagonal_line (Ψ (forest_gram_polynomial W (1+X)))
  have hp : forest_rank_affine p :=
    forest_rank_affine_comp (forest_gram_rank_affine W) (forest_diagonal_line.comp Ψ)
  have h0 : p 0 = Polynomial.X ^ 2 := by
    have he := forest_independent_partition h id (by decide) (by decide) (by decide)
    rw [show forest_block_matrix id = 1 by ext i j; simp [forest_block_matrix,Matrix.one_apply]] at he
    simp [p,he,forest_diagonal_line,forest_edge_polynomial]
    ring
  refine ⟨fun X => (p X).derivative.eval 0,fun X => (p X).derivative.derivative.eval 0,
    forest_rank_affine_comp hp (Polynomial.leval 0),
    forest_rank_affine_comp hp ((Polynomial.leval 0).comp Polynomial.derivative),
    forest_rank_affine_comp hp (((Polynomial.leval 0).comp Polynomial.derivative).comp
      Polynomial.derivative),?_,?_,?_,?_⟩
  · change (p 0).eval 0 = 0
    simp [h0]
  · simp [h0]
  · norm_num [h0]
  intro X hx
  filter_upwards [forest_positive_near X hx] with t ht
  exact forest_diagonal_curvature _ (forest_reduction_stable h ht)
