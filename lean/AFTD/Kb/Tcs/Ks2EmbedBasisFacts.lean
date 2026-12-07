import AFTD.Prelude

/-!
# ks2_embed_basis_facts

Topic: np_completeness   Node: a0faf9d19fa2

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

Extending the rows of a real orthogonal matrix by zero along any equivalence from a coordinate subset gives orthonormal columns and row projection exactly equal to the diagonal indicator of that subset.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable def ks2_embed_basis {D X T : Type*} [DecidableEq D] (S : Finset D) (e : S ≃ X)
    (Q : Matrix X T ℝ) : Matrix D T ℝ := fun i t => if h : i ∈ S then Q (e ⟨i,h⟩) t else 0

theorem ks2_embed_basis_facts {D X T : Type*} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
    [Fintype T] [DecidableEq T] (S : Finset D) (e : S ≃ X) (Q : Matrix X T ℝ)
    (h₁ : Q.transpose*Q=1) (h₂ : Q*Q.transpose=1) :
    (ks2_embed_basis S e Q).transpose*(ks2_embed_basis S e Q)=1 ∧
    ks2_embed_basis S e Q*(ks2_embed_basis S e Q).transpose =
      Matrix.diagonal (fun i => if i ∈ S then (1:ℝ) else 0) := by
  classical
  let B := ks2_embed_basis S e Q
  constructor
  · ext t u
    change (∑ i, B i t * B i u) = _
    have hsum : (∑ i ∈ S, B i t * B i u) = ∑ i, B i t * B i u :=
      sum_subset (subset_univ _) (by intro i _ hi; simp [B,ks2_embed_basis,hi])
    rw [← hsum, sum_subtype S (fun _ => Iff.rfl)]
    have he (z : S) : B z.val t * B z.val u = Q (e z) t * Q (e z) u := by simp [B,ks2_embed_basis,z.property]
    simp_rw [he]
    rw [e.sum_comp (fun x => Q x t * Q x u)]
    exact congrArg (fun M : Matrix T T ℝ => M t u) h₁
  · ext i j
    change (∑ t, B i t * B j t) = _
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have hh := congrArg (fun M : Matrix X X ℝ => M (e ⟨i,hi⟩) (e ⟨j,hj⟩)) h₂
        simpa [B,ks2_embed_basis, hi,hj,Matrix.mul_apply,Matrix.one_apply,Matrix.diagonal_apply] using hh
      · have hne : i ≠ j := fun h => hj (h ▸ hi)
        simp [B,ks2_embed_basis,hj, Matrix.diagonal_apply,hne]
    · simp [B,ks2_embed_basis,hi, Matrix.diagonal_apply, apply_ite]
