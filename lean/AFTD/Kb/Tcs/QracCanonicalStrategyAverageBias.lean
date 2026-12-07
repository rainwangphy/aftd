import AFTD.Prelude
import AFTD.Kb.Tcs.QracCanonicalState
import AFTD.Kb.Tcs.QracCanonicalObservable
import AFTD.Kb.Tcs.QracCanonicalProjectorIdempotent
import AFTD.Kb.Tcs.QracCliffordGeneratorAnticommute
import AFTD.Kb.Tcs.QracCliffordGeneratorMulSelf
import AFTD.Kb.Tcs.QracAverageBias
import AFTD.Kb.Tcs.QracCanonicalProjector
import AFTD.Kb.Tcs.QracCliffordGenerator
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# qrac_canonical_strategy_average_bias

Topic: quantum   Node: 0d58ea4f9c9d

Provenance: formalization of a published result. Source: arXiv:2612.05055, Section 2.3.3, Eq. (30) and (31) (the canonical Clifford strategy attains the optimal average bias), stated for any identification W of the canonical code space with C^d.

Let n ≥ 2 be a natural number and d = 2^(n−1). Let W be a complex matrix with rows indexed by Fin d and columns indexed by Fin n → Bool such that W * Wᴴ = 1 (the d × d identity) and Wᴴ * W = qrac_canonical_projector n. Then the strategy with states x ↦ W * qrac_canonical_state n x * Wᴴ and observables i ↦ W * qrac_canonical_observable n i * Wᴴ has qrac_average_bias n d equal to the real number Real.sqrt (1 − 1/n).
-/

namespace QracBias
open Finset

noncomputable def chi {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℂ := if x i then (-1:ℂ) else 1

theorem chi_flip {n : ℕ} (i l : Fin n) (x : Fin n → Bool) :
    chi i (Function.update x l (!(x l))) = if l = i then - chi i x else chi i x := by
  unfold chi
  by_cases h : l = i
  · subst h; simp; cases x l <;> simp
  · rw [if_neg h, Function.update_of_ne (Ne.symm h)]

theorem sandwich_diag {n : ℕ} (k l i : Fin n) (x : Fin n → Bool) :
    (qrac_clifford_generator n k * Matrix.diagonal (chi i) * qrac_clifford_generator n l) x x =
      if k = l then (if l = i then - chi i x else chi i x) else 0 := by
  rw [Matrix.mul_apply, sum_eq_single (Function.update x l (!(x l)))]
  · rw [Matrix.mul_diagonal, QracCanon.gen_apply l, if_pos rfl, QracCanon.gen_apply k, chi_flip]
    by_cases hkl : k = l
    · subst hkl
      have h : x = Function.update (Function.update x k (!(x k))) k (!(Function.update x k (!(x k)) k)) := by
        simp
      rw [if_pos h, if_pos rfl, QracCanon.sgn_flip_ge x k k le_rfl]
      have := QracCanon.sgn_sq k x
      linear_combination (if k = i then - chi i x else chi i x) * this
    · rw [if_neg hkl, if_neg, zero_mul, zero_mul]
      intro h
      have := congrFun h k
      rw [Function.update_self, Function.update_of_ne hkl] at this
      cases hx : x k <;> simp [hx] at this
  · intro z _ hz
    rw [QracCanon.gen_apply l z x, if_neg hz, mul_zero]
  · intro h; exact absurd (mem_univ _) h

theorem sum_sandwich_diag {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    ((∑ k : Fin n, qrac_clifford_generator n k) * Matrix.diagonal (chi i) *
      (∑ k : Fin n, qrac_clifford_generator n k)) x x = ((n:ℂ) - 2) * chi i x := by
  rw [Finset.sum_mul, Finset.sum_mul, Matrix.sum_apply]
  have h : ∀ k : Fin n, (qrac_clifford_generator n k * Matrix.diagonal (chi i) *
      (∑ l : Fin n, qrac_clifford_generator n l)) x x = if k = i then - chi i x else chi i x := by
    intro k
    rw [Finset.mul_sum, Matrix.sum_apply]
    simp only [sandwich_diag]
    rw [Finset.sum_ite_eq univ k]
    simp
  rw [Finset.sum_congr rfl (fun k _ => h k)]
  have h2 : ∀ k : Fin n, (if k = i then - chi i x else chi i x) =
      chi i x - (if k = i then 2 * chi i x else 0) := by
    intro k; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun k _ => h2 k), Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_ite_eq' univ i]
  simp
  ring

theorem J_diag (n : ℕ) (x : Fin n → Bool) :
    (∑ k : Fin n, qrac_clifford_generator n k) x x = 0 := by
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ => QracCanon.gen_diag k x

theorem pdp_diag (n : ℕ) (hn : 1 ≤ n) (i : Fin n) (x : Fin n → Bool) :
    (qrac_canonical_projector n * Matrix.diagonal (chi i) * qrac_canonical_projector n) x x =
      (1/2 : ℂ) * (1 - 1/(n:ℂ)) * chi i x := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs := Real.mul_self_sqrt hn0.le
  have hr : (1 / Real.sqrt n) * (1 / Real.sqrt n) * (n:ℝ) = 1 := by
    rw [div_mul_div_comm, one_mul, hs, one_div, inv_mul_cancel₀ hn0.ne']
  have hc : ((1 / Real.sqrt (n:ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (n:ℝ) : ℝ) : ℂ) * (n:ℂ) = 1 := by
    exact_mod_cast hr
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  set c : ℂ := ((1 / Real.sqrt (n:ℝ) : ℝ) : ℂ) with hcdef
  set S : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := ∑ k : Fin n, qrac_clifford_generator n k with hS
  set D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.diagonal (chi i) with hD
  have e : qrac_canonical_projector n * D * qrac_canonical_projector n =
      (1/4 : ℂ) • (D + c • (S * D) + c • (D * S) + (c*c) • (S * D * S)) := by
    unfold qrac_canonical_projector
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, smul_add, smul_smul,
      ← hS, ← hcdef]
    module
  rw [e]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have h1 : (S * D) x x = 0 := by
    rw [hD, Matrix.mul_diagonal, hS, J_diag, zero_mul]
  have h2 : (D * S) x x = 0 := by
    rw [hD, Matrix.diagonal_mul, hS, J_diag, mul_zero]
  have h3 : (S * D * S) x x = ((n:ℂ) - 2) * chi i x := sum_sandwich_diag i x
  have h4 : D x x = chi i x := by rw [hD, Matrix.diagonal_apply_eq]
  rw [h1, h2, h3, h4]
  have hcc : c * c = 1 / (n:ℂ) := by
    field_simp; linear_combination hc
  rw [hcc]
  field_simp
  ring

theorem state_trace_mul (n : ℕ) (x : Fin n → Bool) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (qrac_canonical_state n x * A).trace =
      2 * (qrac_canonical_projector n * A * qrac_canonical_projector n) x x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qrac_canonical_state,
    QracCanon.proj_star_symm, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem point_trace (n : ℕ) (hn : 2 ≤ n) (W : Matrix (Fin (2^(n-1))) (Fin n → Bool) ℂ)
    (h2 : W.conjTranspose * W = qrac_canonical_projector n) (i : Fin n) (x : Fin n → Bool) :
    ((W * qrac_canonical_state n x * W.conjTranspose) *
      (W * qrac_canonical_observable n i * W.conjTranspose)).trace =
      ((Real.sqrt (1 - 1/(n:ℝ)) : ℝ) : ℂ) * chi i x := by
  have hP := qrac_canonical_projector_idempotent n (by omega)
  have e1 : ((W * qrac_canonical_state n x * W.conjTranspose) *
      (W * qrac_canonical_observable n i * W.conjTranspose)).trace =
      (qrac_canonical_state n x * (qrac_canonical_projector n * qrac_canonical_observable n i *
        qrac_canonical_projector n)).trace := by
    rw [← h2]
    calc ((W * qrac_canonical_state n x * W.conjTranspose) *
          (W * qrac_canonical_observable n i * W.conjTranspose)).trace
        = (W * (qrac_canonical_state n x * W.conjTranspose *
            (W * qrac_canonical_observable n i * W.conjTranspose))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((qrac_canonical_state n x * W.conjTranspose *
            (W * qrac_canonical_observable n i * W.conjTranspose)) * W).trace :=
          Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e1, state_trace_mul]
  have e2 : qrac_canonical_projector n * (qrac_canonical_projector n * qrac_canonical_observable n i *
      qrac_canonical_projector n) * qrac_canonical_projector n =
      ((1 / Real.sqrt (1 - 1/(n:ℝ)) : ℝ) : ℂ) •
        (qrac_canonical_projector n * Matrix.diagonal (chi i) * qrac_canonical_projector n) := by
    have hobs : qrac_canonical_observable n i = ((1 / Real.sqrt (1 - 1/(n:ℝ)) : ℝ) : ℂ) •
        (qrac_canonical_projector n * Matrix.diagonal (chi i) * qrac_canonical_projector n) := rfl
    rw [hobs]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    congr 1
    rw [hP, ← Matrix.mul_assoc (qrac_canonical_projector n) (qrac_canonical_projector n), hP,
      ← Matrix.mul_assoc (qrac_canonical_projector n) (qrac_canonical_projector n), hP]
  rw [e2, Matrix.smul_apply, pdp_diag n (by omega), smul_eq_mul]
  have hpos : (0:ℝ) < 1 - 1/(n:ℝ) := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    have : 1/(n:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hdiv : (1 - 1/(n:ℝ)) / Real.sqrt (1 - 1/(n:ℝ)) = Real.sqrt (1 - 1/(n:ℝ)) := Real.div_sqrt
  have hR : (1 / Real.sqrt (1 - 1/(n:ℝ))) * (1 - 1/(n:ℝ)) = Real.sqrt (1 - 1/(n:ℝ)) := by
    rw [one_div, inv_mul_eq_div]; exact hdiv
  have hC : (((1 / Real.sqrt (1 - 1/(n:ℝ)) : ℝ)) : ℂ) * (1 - 1/(n:ℂ)) =
      ((Real.sqrt (1 - 1/(n:ℝ)) : ℝ) : ℂ) := by
    conv_rhs => rw [← hR]
    push_cast
    try ring
  linear_combination (chi i x) * hC

end QracBias

theorem qrac_canonical_strategy_average_bias (n : ℕ) (hn : 2 ≤ n)
    (W : Matrix (Fin (2^(n-1))) (Fin n → Bool) ℂ) (h1 : W * W.conjTranspose = 1)
    (h2 : W.conjTranspose * W = qrac_canonical_projector n) :
    qrac_average_bias n (2^(n-1)) (fun x => W * qrac_canonical_state n x * W.conjTranspose)
      (fun i => W * qrac_canonical_observable n i * W.conjTranspose) = Real.sqrt (1 - 1/(n:ℝ)) := by
  unfold qrac_average_bias
  have hterm : ∀ (i : Fin n) (x : Fin n → Bool),
      (if x i then (-1 : ℝ) else 1) * ((W * qrac_canonical_state n x * W.conjTranspose *
        (W * qrac_canonical_observable n i * W.conjTranspose)).trace).re = Real.sqrt (1 - 1/(n:ℝ)) := by
    intro i x
    rw [QracBias.point_trace n hn W h2 i x]
    unfold QracBias.chi
    cases x i <;> simp
  simp only [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, nsmul_eq_mul]
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
