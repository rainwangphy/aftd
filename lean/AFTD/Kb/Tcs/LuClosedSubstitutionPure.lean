import AFTD.Prelude
import AFTD.Kb.Tcs.LuDyadicLift
import AFTD.Kb.Tcs.LuPeriodicRatio
import AFTD.Kb.Tcs.LuRatioSubstitution
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuReflectedMultiplier

/-!
# lu_closed_substitution_pure

Topic: graphs   Node: f47bfda319ab

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Finite runs for lu_two_scale_girth_limit and the remaining field of order five. Experiments 65117, 65120, 65123.

A closed sequence of transfer gauge changes preserves purity under substitution X to X^m. Suppose a matrix H of nonzero determinant intertwines the output with a scalar multiple of the input after substitution. The output length is m times the positive input length and all weights are nonzero. Apply LUJac.trace_similar, use the input identity at X^m and compare the leading coefficients by LUThick.jac_head and Matrix.trace_fin_two to remove the scalar. Then use LUFold.valid_of_X.
-/

open Polynomial LUJac LUThick in
theorem lu_closed_substitution_pure {F : Type} [Field F] {m : ℕ} (hm : 0 < m)
    {u v : List F} (l : v.length = m*u.length) (pos : 0< u.length)
    (hu : Valid u) (nv : ∀ b ∈ v, b≠0) {H : Mat F} (hd : H.det≠0) {a : F}
    (eq : P X v * H = H * (C a • P (X^m) u)) : Valid v := by
  have hsim : (P X v).trace = (C a • P (X^m) u).trace :=
    trace_similar (P X v) (C a • P (X^m) u) H eq hd
  have hdeg : 0 < natDegree ((X : F[X]) ^ m) := by
    rw [natDegree_pow, natDegree_X, mul_one]
    exact hm
  have htu : (P (X^m) u).trace = (X : F[X]) ^ (m * u.length) := by
    rw [hu.2 (X^m) hdeg, ← pow_mul]
  have htr : (P X v).trace = C a * (X : F[X]) ^ v.length := by
    rw [hsim, Matrix.trace_smul, smul_eq_mul, htu, ← l]
  have hvpos : 0 < v.length := by
    rw [l]
    exact Nat.mul_pos hm pos
  have hhead := jac_head v hvpos
  have hcoeff : ((P X v).trace).coeff v.length = 1 := by
    rw [Matrix.trace_fin_two]
    simp [coeff_add, hhead.2.1, hhead.2.2.2.2]
  have ha : a = 1 := by
    have h1 : ((P X v).trace).coeff v.length = (C a * (X : F[X]) ^ v.length).coeff v.length := by
      rw [htr]
    rw [hcoeff] at h1
    simp at h1
    exact h1.symm
  have htv : (P X v).trace = (X : F[X]) ^ v.length := by
    rw [htr, ha, map_one, one_mul]
  exact LUFold.valid_of_X nv htv
