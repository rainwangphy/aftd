import AFTD.Prelude
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuTernaryMultiplier

/-!
# lu_rotation_row_completion

Topic: graphs   Node: 8fad1b825a54

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. The two-line criterion in In2157/Notes.md, experiments 65212 and 65221.

Complete a reduced top row (U,V) at a monic modulus f of degree 2k with f(0) nonzero, also prescribing the projective bottom row (p,q) at zero. The top row has degrees below k and exactly k with V monic, u the degree k−1 coefficient of U, u+1 nonzero. Find W,S of degrees k,k+1 with leading terms −1,1, determinant (u+1)f and the specified direction at zero. By coprimality solve US=(u+1)f modulo V with a remainder S0 below k. Put S=S0+XV, then W is the exact quotient. Compare degree 2k coefficients. Add a constant times (U,V) to (W,S) to fit the direction, using the separation at zero.
-/

open Polynomial Finset

lemma lu_rotation_row_completion_coeff_mul_top {F : Type*} [Semiring F] {k : ℕ} (hk : 0 < k)
    {A B : F[X]} (hA : A.natDegree < k) (hB : B.IsMonicOfDegree (k + 1)) :
    (A * B).coeff (2 * k) = A.coeff (k - 1) := by
  rw [coeff_mul]
  have h_pair : (k - 1, k + 1) ∈ HasAntidiagonal.antidiagonal (2 * k) := by
    rw [HasAntidiagonal.mem_antidiagonal]
    omega
  have h_sub : {(k - 1, k + 1)} ⊆ HasAntidiagonal.antidiagonal (2 * k) := by
    rw [singleton_subset_iff]
    exact h_pair
  rw [← sum_subset h_sub]
  · simp only [sum_singleton]
    have hBk : B.coeff (k + 1) = 1 := by
      have := hB.monic.coeff_natDegree
      rwa [hB.natDegree_eq] at this
    rw [hBk, mul_one]
  · intro x hx hx_not
    rw [mem_singleton] at hx_not
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : x.1 < k
    · have hx1_ne : x.1 ≠ k - 1 := by
        intro hx1
        apply hx_not
        ext
        · exact hx1
        · dsimp; omega
      have h2 : k + 1 < x.2 := by
        omega
      have hB0 : B.coeff x.2 = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hB.natDegree_eq]; exact h2)
      rw [hB0, mul_zero]
    · have h1' : k ≤ x.1 := by omega
      have hA0 : A.coeff x.1 = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hA h1')
      rw [hA0, zero_mul]

lemma lu_rotation_row_completion_natDegree_mul_le_top {F : Type*} [Semiring F] {k : ℕ}
    {A B : F[X]} (hA : A.natDegree < k) (hB : B.natDegree = k + 1) :
    (A * B).natDegree ≤ 2 * k := by
  refine le_trans natDegree_mul_le ?_
  have : A.natDegree ≤ k - 1 := Nat.le_pred_of_lt hA
  rw [hB]
  omega

open Polynomial LUCurve in
theorem lu_rotation_row_completion {F : Type} [Field F] {k : ℕ} (hk : 0 < k)
    {U V f : F[X]} (fm : f.Monic) (fd : f.natDegree = 2*k) (f0 : f.eval 0 ≠ 0)
    (cop : IsCoprime U V) (du : U.natDegree < k) (vm : V.Monic) (vd : V.natDegree = k)
    (reg : U.coeff (k-1)+1 ≠ 0) {p q : F} (sep : U.eval 0 * q ≠ V.eval 0 * p) :
    ∃ W S : F[X], W.natDegree = k ∧ W.coeff k = -1 ∧
      S.Monic ∧ S.natDegree = k+1 ∧ U*S-V*W = C (U.coeff (k-1)+1)*f ∧
      W.eval 0 * q = S.eval 0 * p := by
  set u := U.coeff (k - 1)
  set tgt := C (u + 1) * f
  rcases cop with ⟨a, b, hab⟩
  set S0 := (a * tgt) % V
  set Q := (a * tgt) / V
  have h_div : a * tgt = V * Q + S0 := (EuclideanDomain.div_add_mod (a * tgt) V).symm
  have hS0_deg : S0.natDegree < k := by
    rw [← vd]
    apply natDegree_mod_lt
    rw [vd]
    exact ne_of_gt hk
  set W0 := -(Q * U + b * tgt)
  set S1 := S0 + X * V
  set W1 := W0 + X * U
  have h_det1 : U * S1 - V * W1 = tgt := by
    dsimp [S1, W1, W0]
    linear_combination -U * h_div + tgt * hab
  have h_denom : U.eval 0 * q - V.eval 0 * p ≠ 0 := sub_ne_zero.mpr sep
  set c := (S1.eval 0 * p - W1.eval 0 * q) / (U.eval 0 * q - V.eval 0 * p)
  set S := S1 + C c * V
  set W := W1 + C c * U
  have h_det : U * S - V * W = tgt := by
    dsimp [S, W]
    linear_combination h_det1
  have h_eval : W.eval 0 * q = S.eval 0 * p := by
    dsimp [W, S, c]
    simp only [eval_add, eval_mul, eval_C]
    have h_cancel : (S1.eval 0 * p - W1.eval 0 * q) / (U.eval 0 * q - V.eval 0 * p) *
      (U.eval 0 * q - V.eval 0 * p) = S1.eval 0 * p - W1.eval 0 * q :=
      div_mul_cancel₀ _ h_denom
    linear_combination h_cancel
  have hS_eq : S = S0 + (X + C c) * V := by
    dsimp [S, S1]
    ring
  have hV_deg : V.IsMonicOfDegree k := ⟨vd, vm⟩
  have hX : (X + C c : F[X]).IsMonicOfDegree 1 := isMonicOfDegree_X_add_one c
  have hprod : ((X + C c) * V).IsMonicOfDegree (k + 1) := by
    have := hX.mul hV_deg
    rwa [add_comm 1 k] at this
  have hS_mon : S.IsMonicOfDegree (k + 1) := by
    rw [hS_eq]
    apply hprod.add_left
    exact lt_trans hS0_deg (lt_add_one k)
  have hS_monic : S.Monic := hS_mon.monic
  have hS_natdeg : S.natDegree = k + 1 := hS_mon.natDegree_eq
  have hC_ne : C (u + 1) ≠ 0 := C_ne_zero.mpr reg
  have htgt_deg : tgt.natDegree = 2 * k := by
    dsimp [tgt]
    rw [natDegree_mul hC_ne fm.ne_zero, natDegree_C, zero_add, fd]
  have htgt_coeff : tgt.coeff (2 * k) = u + 1 := by
    dsimp [tgt]
    rw [coeff_C_mul, ← fd, fm.coeff_natDegree, mul_one]
  have hUS_coeff : (U * S).coeff (2 * k) = u := lu_rotation_row_completion_coeff_mul_top hk du hS_mon
  have hUS_deg : (U * S).natDegree ≤ 2 * k := lu_rotation_row_completion_natDegree_mul_le_top du hS_natdeg
  set P := V * W
  have hP_def : P = U * S - tgt := by
    dsimp [P]
    linear_combination -h_det
  have hP_coeff2k : P.coeff (2 * k) = -1 := by
    rw [hP_def, coeff_sub, hUS_coeff, htgt_coeff]
    ring
  have hP_zero : ∀ m, 2 * k < m → P.coeff m = 0 := by
    intro m hm
    rw [hP_def, coeff_sub]
    have h1 : (U * S).coeff m = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hUS_deg hm)
    have h2 : tgt.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by rw [htgt_deg]; exact hm)
    rw [h1, h2, sub_zero]
  have hP_ne_zero : P.coeff (2 * k) ≠ 0 := by
    rw [hP_coeff2k]
    exact neg_ne_zero.mpr one_ne_zero
  have hP_le : P.natDegree ≤ 2 * k := natDegree_le_iff_coeff_eq_zero.mpr hP_zero
  have hP_ge : 2 * k ≤ P.natDegree := le_natDegree_of_ne_zero hP_ne_zero
  have hP_deg : P.natDegree = 2 * k := le_antisymm hP_le hP_ge
  have hP_lc : P.leadingCoeff = -1 := by
    rw [leadingCoeff, hP_deg, hP_coeff2k]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hP_lc
    exact (neg_ne_zero.mpr one_ne_zero) hP_lc.symm
  have hW_ne : W ≠ 0 := by
    intro hW0
    have : P = 0 := by dsimp [P]; rw [hW0, mul_zero]
    exact hP_ne this
  have h_mul_deg : (V * W).natDegree = V.natDegree + W.natDegree :=
    natDegree_mul vm.ne_zero hW_ne
  have hW_deg : W.natDegree = k := by
    have : (V * W).natDegree = 2 * k := hP_deg
    omega
  have h_lc : (V * W).leadingCoeff = V.leadingCoeff * W.leadingCoeff :=
    leadingCoeff_mul V W
  have hW_coeff : W.coeff k = -1 := by
    have h_lc' : W.leadingCoeff = -1 := by
      have : (V * W).leadingCoeff = -1 := hP_lc
      rw [h_lc, vm.leadingCoeff, one_mul] at this
      exact this
    rw [← hW_deg]
    exact h_lc'
  refine ⟨W, S, hW_deg, hW_coeff, hS_monic, hS_natdeg, h_det, h_eval⟩
