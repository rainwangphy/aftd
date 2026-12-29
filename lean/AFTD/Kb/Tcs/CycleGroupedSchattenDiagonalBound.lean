import AFTD.Prelude
import AFTD.Kb.Tcs.CircularDistance

/-!
# CycleGroupedSchattenDiagonalBound

Topic: quantum   Node: ce07e3b5194a

Provenance: helper lemma. step towards fraction_graph_indefinite_schatten_compression_sharp_bound

The operator form of the fraction-graph Schatten compression conjecture: for q >= 2, n >= 2q, a Hermitian operator T on a finite-dimensional complex inner product space with an orthonormal eigenbasis (b j) and real eigenvalues l j, and circularly grouped families of vectors v i a (i in Fin n, a in Fin r) with real diagonal values dval i a = <v i a, T v i a>, such that (i) vectors in the same group are T-orthogonal off the diagonal, (ii) vectors in the same group with nonzero diagonal are orthogonal and (iii) far groups (circular distance >= q) are T-orthogonal, and every vector with nonzero diagonal has norm 1, one has sum_i sum_a |dval i a|^p <= q * sum_j |l j|^p for every real p >= 1.
-/

open scoped InnerProductSpace in
/-- The operator/diagonal form of the fraction-graph Schatten compression bound, packaged as a single Prop. -/
def CycleGroupedSchattenDiagonalBound : Prop := ∀ {E κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype κ]
    (q n r : ℕ), 2 ≤ q → 2 * q ≤ n →
    ∀ (T : E →ₗ[ℂ] E) (b : OrthonormalBasis κ ℂ E) (l : κ → ℝ),
      (∀ j, T (b j) = (l j : ℂ) • b j) →
    ∀ (v : Fin n → Fin r → E) (dval : Fin n → Fin r → ℝ),
      (∀ i a, ⟪v i a, T (v i a)⟫_ℂ = (dval i a : ℂ)) →
      (∀ i a c, a ≠ c → ⟪v i a, T (v i c)⟫_ℂ = 0) →
      (∀ i a c, a ≠ c → dval i a ≠ 0 → dval i c ≠ 0 → ⟪v i a, v i c⟫_ℂ = 0) →
      (∀ i j, q ≤ circular_distance n i j → ∀ a c, ⟪v i a, T (v j c)⟫_ℂ = 0) →
      (∀ i a, dval i a ≠ 0 → ‖v i a‖ = 1) →
    ∀ (p : ℝ), 1 ≤ p →
      ∑ i : Fin n, ∑ a : Fin r, |dval i a| ^ p ≤ (q : ℝ) * ∑ j : κ, |l j| ^ p
