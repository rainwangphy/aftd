import AFTD.Prelude
import AFTD.Kb.Tcs.SchattenDiagonalFormSumLe
import AFTD.Kb.Tcs.SchattenPower
import AFTD.Kb.Tcs.IsOrthogonalProjection

/-!
# schatten_power_sum_orthogonal_compressions

Topic: quantum   Node: c23432f2681c

Provenance: helper lemma. OP-3542. Projection case of arXiv:2612.15316, Lemma 13, equation (24), also used in Proposition 14.

For a Hermitian matrix S, a finite family of orthogonal projections with Qᵢ S Qⱼ zero at all distinct indices, and any real p ≥ 1, the sum of the Schatten p-powers of the compressions is at most the Schatten p-power of S.
-/

set_option maxHeartbeats 1400000

namespace SChat
open Matrix
open scoped InnerProductSpace
variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Vec (d : ℕ) := EuclideanSpace ℂ (Fin d)
lemma action (A B : Mat d) (u : Vec d) :
    A.toEuclideanLin (B.toEuclideanLin u) = (A*B).toEuclideanLin u := by
  exact congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec u.ofLp A B)
lemma eigen {A : Mat d} (h : A.IsHermitian) (j : Fin d) :
    A.toEuclideanLin (h.eigenvectorBasis j) =
      (h.eigenvalues j : ℂ) • h.eigenvectorBasis j := by
  ext i
  have e := congrFun (h.mulVec_eigenvectorBasis j) i
  change (A *ᵥ (h.eigenvectorBasis j).ofLp) i = (h.eigenvalues j : ℂ) * h.eigenvectorBasis j i
  simpa [Complex.real_smul] using e
lemma sandwich {S P : Mat d} (hs : S.IsHermitian) (hp : is_orthogonal_projection P) :
    (P*S*P).IsHermitian := by
  change (P*S*P)ᴴ = _
  rw [conjTranspose_mul,conjTranspose_mul,hp.1.eq,hs.eq,Matrix.mul_assoc]
lemma projected_unit {S P : Mat d} (hp : is_orthogonal_projection P)
    {a : ℝ} (ha : a ≠ 0) {u : Vec d} (e : (P*S*P).toEuclideanLin u = (a:ℂ) • u) :
    P.toEuclideanLin u = u := by
  have h := congrArg P.toEuclideanLin e
  rw [map_smul, action, ← Matrix.mul_assoc, ← Matrix.mul_assoc,hp.2,e] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr ha) h.symm
lemma form {P Q : Mat d} (hp : is_orthogonal_projection P) (S : Mat d) (u v : Vec d) :
    ⟪P.toEuclideanLin u, S.toEuclideanLin (Q.toEuclideanLin v)⟫_ℂ =
    ⟪u, (P*S*Q).toEuclideanLin v⟫_ℂ := by
  rw [(Matrix.isSymmetric_toEuclideanLin_iff.mpr hp.1) u _, action, action]
end SChat

open scoped InnerProductSpace in
theorem schatten_power_sum_orthogonal_compressions
    {ι : Type} [Fintype ι] {d : ℕ} (p : ℝ) (hp : 1 ≤ p)
    (S : Matrix (Fin d) (Fin d) ℂ) (hS : S.IsHermitian)
    (Q : ι → Matrix (Fin d) (Fin d) ℂ)
    (hQ : ∀ i, is_orthogonal_projection (Q i))
    (hor : ∀ i j, i ≠ j → Q i * S * Q j = 0) :
    ∑ i, schatten_power (Q i * S * Q i) p ≤ schatten_power S p := by
  classical
  let H := fun i => SChat.sandwich hS (hQ i)
  let v := fun a : ι × Fin d => (Q a.1).toEuclideanLin ((H a.1).eigenvectorBasis a.2)
  let l := fun a : ι × Fin d => (H a.1).eigenvalues a.2
  have diag (a b : ι × Fin d) :
      ⟪v a,S.toEuclideanLin (v b)⟫_ℂ = if a=b then (l a:ℂ) else 0 := by
    rcases a with ⟨i,u⟩
    rcases b with ⟨j,w⟩
    dsimp only [v,l]
    rw [SChat.form (hQ i)]
    by_cases h : i=j
    · subst j
      rw [SChat.eigen (H i),inner_smul_right,
        (orthonormal_iff_ite.mp (H i).eigenvectorBasis.orthonormal) u w]
      by_cases eq : u=w
      · subst w; simp
      · simp [eq]
    · rw [hor i j h]
      simp [h]
  have unit (a : ι × Fin d) (hl : l a ≠ 0) : ‖v a‖ = 1 := by
    unfold v
    rw [SChat.projected_unit (hQ a.1) hl (SChat.eigen (H a.1) a.2)]
    exact (H a.1).eigenvectorBasis.orthonormal.1 a.2
  have b := schatten_diagonal_form_sum_le S.toEuclideanLin hS.eigenvectorBasis hS.eigenvalues
    (SChat.eigen hS) v l diag unit p hp
  rw [Fintype.sum_prod_type] at b
  have eq (i) : schatten_power (Q i*S*Q i) p = ∑ j, |l (i,j)|^p := by
    rw [schatten_power,dif_pos (H i)]
  simp_rw [eq]
  rw [schatten_power,dif_pos hS]
  exact b
