import AFTD.Prelude
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuExactSplitWindows

/-!
# lu_joint_zero_head_limit

Topic: graphs   Node: 0d16279c9767

Provenance: helper lemma. OP-3475, arXiv:2612.15984 Conjecture 1. Obstruction to doubling the depth in the simultaneous window construction, experiment 64928 using lu_joint_heads.

Let K be nonzero over any field. Suppose m>0, Q of degree m agrees with X^m to r slots below the leading term, U has degree below m−r, and XU(X^m−U)≡K modulo Q. Then 2r<m. More precisely V=X^m−U−Q also has degree below m−r and XUV−K=QJ with J nonzero of degree less than m−2r. The auxiliaries satisfy (XU+J)(XV+J)=X^(m+1)J+J²+KX. Thus even allowing the modulus to depend on the root cannot realize every pair of windows of length ceil(m/2).
-/

open Polynomial LUCurve in
theorem lu_joint_zero_head_limit {F : Type} [Field F] {K : F} {m r : ℕ}
    (hk : K ≠ 0) (hm : 0 < m) {Q U : F[X]} (dq : Q.natDegree = m)
    (hq : Low (Q-X^m) (m-r)) (hu : Low U (m-r))
    (root : Q ∣ X*U*(X^m-U)-C K) :
    2*r < m ∧
    ∃ V J : F[X], Low V (m-r) ∧ Q=X^m-U-V ∧ J ≠ 0 ∧
      J.natDegree + 2*r < m ∧ Q*J = X*U*V-C K ∧
      (X*U+J)*(X*V+J)=X^(m+1)*J+J^2+X*C K := by
  classical
  let V := X^m-U-Q
  have low : Low V (m-r) := by
    have z : Low (0:F[X]) (m-r) := by intro i _;simp
    rw [show V=0-(Q-X^m)-U by unfold V;ring]
    exact LUHeads.sub_low (LUHeads.sub_low z hq) hu
  obtain ⟨P,hP⟩ := root
  let J := P-X*U
  have eq : Q*J=X*U*V-C K := by unfold J V;linear_combination -hP
  have nz : X*U*V-C K ≠ 0 := by
    intro e
    have t := congrArg (eval (0:F)) e
    simp [hk] at t
  have a := mul_ne_zero_iff.mp (eq.symm ▸ nz : Q*J ≠ 0)
  have h : m+J.natDegree < m-r+(m-r) := by
    rw [←dq] at hu low hm ⊢
    rw [←natDegree_mul a.1 a.2,eq]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    rw [natDegree_C]
    by_cases uz : U = 0
    · simp [uz] at eq
      have s := congrArg natDegree eq
      rw [natDegree_mul a.1 a.2,natDegree_neg,natDegree_C] at s
      omega
    by_cases vz : V = 0
    · simp [vz] at eq
      have s := congrArg natDegree eq
      rw [natDegree_mul a.1 a.2,natDegree_neg,natDegree_C] at s
      omega
    have u := hu.deg uz
    have v := low.deg vz
    rw [natDegree_mul (mul_ne_zero X_ne_zero uz) vz,natDegree_mul X_ne_zero uz,natDegree_X]
    omega
  refine ⟨by omega,V,J,low,by unfold V;ring,a.2,by omega,eq,?_⟩
  rw [pow_succ]
  unfold V at *
  linear_combination -X*eq
