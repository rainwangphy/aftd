import AFTD.Prelude
import AFTD.Kb.Tcs.IsToroidal

/-!
# schur_positive_definite_toroidal_nonempty

Topic: quantum   Node: 83998eb609ac

Provenance: original. Related work: arXiv:2003.14405

For every integer n ≥ 2, there exists a positive definite complex n by n correlation matrix C with all diagonal entries equal to 1 that is toroidal (admits a convex decomposition into phase projectors).
-/

open scoped ComplexOrder BigOperators in
/-- Existence of a positive definite toroidal correlation matrix of order n for every n ≥ 2. -/
theorem schur_positive_definite_toroidal_nonempty (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : Matrix (Fin n) (Fin n) ℂ,
      C.PosDef ∧ (∀ i, C i i = 1) ∧ is_toroidal C := by
  have : NeZero n := ⟨by omega⟩
  let ψ : AddChar (ZMod n) ℂ :=
    have hroot : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
      Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    AddChar.zmodChar n ((IsPrimitiveRoot.iff_def _ n).mp hroot).1
  have hψ_prim : ψ.IsPrimitive := by
    have hroot : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
      Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    exact AddChar.zmodChar_primitive_of_primitive_root n hroot
  refine ⟨1, Matrix.PosDef.one, fun i => by simp, ?_⟩
  refine ⟨n, fun _ => (1 : ℝ) / n,
    fun j k => ψ (ZMod.finEquiv n j * ZMod.finEquiv n k), ?_, ?_, ?_, ?_⟩
  · intro j
    positivity
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    exact mul_one_div_cancel hn0
  · intro j k
    have hR : 0 < ringChar (ZMod n) := by
      rw [ZMod.ringChar_zmod_n]
      exact NeZero.pos n
    have H := ψ.val_mem_rootsOfUnity (ZMod.finEquiv n j * ZMod.finEquiv n k) hR
    exact Complex.norm_eq_one_of_mem_rootsOfUnity H
  · ext k l
    rw [Matrix.one_apply]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    have star_psi_apply (a : ZMod n) : star (ψ a) = ψ (-a) := by
      have hR : 0 < ringChar (ZMod n) := by
        rw [ZMod.ringChar_zmod_n]
        exact NeZero.pos n
      change starRingEnd ℂ (ψ a) = ψ (-a)
      rw [AddChar.starComp_apply hR]
      simp
    have hprod (j : Fin n) :
        ψ (ZMod.finEquiv n j * ZMod.finEquiv n k) * star (ψ (ZMod.finEquiv n j * ZMod.finEquiv n l)) =
        ψ (ZMod.finEquiv n j * (ZMod.finEquiv n k - ZMod.finEquiv n l)) := by
      rw [star_psi_apply, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [hprod]
    rw [← Finset.mul_sum]
    have hequiv : (∑ i : Fin n, ψ (ZMod.finEquiv n i * (ZMod.finEquiv n k - ZMod.finEquiv n l))) =
        ∑ x : ZMod n, ψ (x * (ZMod.finEquiv n k - ZMod.finEquiv n l)) :=
      (ZMod.finEquiv n).bijective.sum_comp (fun x => ψ (x * (ZMod.finEquiv n k - ZMod.finEquiv n l)))
    rw [hequiv]
    have hsum := AddChar.sum_mulShift (ZMod.finEquiv n k - ZMod.finEquiv n l) hψ_prim
    simp only [ZMod.card] at hsum
    rw [hsum]
    have hiff : ((ZMod.finEquiv n k - ZMod.finEquiv n l = 0) : Prop) ↔ k = l := by
      rw [sub_eq_zero]
      exact (ZMod.finEquiv n).injective.eq_iff
    by_cases h : k = l
    · have h' : (ZMod.finEquiv n k - ZMod.finEquiv n l = 0) := hiff.mpr h
      rw [if_pos h', if_pos h]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      exact (one_div_mul_cancel hn0).symm
    · have h' : ¬(ZMod.finEquiv n k - ZMod.finEquiv n l = 0) := fun eq => h (hiff.mp eq)
      rw [if_neg h', if_neg h]
      push_cast
      ring
