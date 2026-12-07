import AFTD.Prelude
import AFTD.Kb.Tcs.QracAngleState
import AFTD.Kb.Tcs.QracAngleObservable
import AFTD.Kb.Tcs.QracAverageBias
import AFTD.Kb.Tcs.IsAngleConfig
import AFTD.Kb.Tcs.QracAngleProjector
import AFTD.Kb.Tcs.QracParityOperator
import AFTD.Kb.Tcs.QracCliffordGenerator
import AFTD.Kb.Tcs.QracCliffordGeneratorAnticommute
import AFTD.Kb.Tcs.QracCliffordGeneratorMulSelf
import AFTD.Kb.Tcs.QracCanonicalProjectorIdempotent
import AFTD.Kb.Tcs.QracAngleProjectorIdempotent
import AFTD.Kb.Tcs.QracCanonicalStrategyAverageBias

/-!
# qrac_angle_strategy_average_bias

Topic: quantum   Node: 8ed4c0833c2f

Provenance: formalization of a published result. Source: arXiv:2612.05055, Appendix F.2, Eq. (264)-(269): every angle strategy attains the average bias sqrt(1 - 2/n). The Lean transports the ambient operators to Fin (2^(n-2)) by a matrix W with W W^H = 1 and W^H W = P_theta, since qrac_average_bias takes matrices on Fin d

For every n ≥ 4, every θ : Fin n → ℝ with is_angle_config n θ (that is, ∑ j, exp(2 i θ_j) = 0), and every complex matrix W with rows indexed by Fin (2^(n-2)) and columns by Fin n → Bool such that W * W.conjTranspose = 1 and W.conjTranspose * W = qrac_angle_projector n θ, the strategy with states x ↦ W * qrac_angle_state n θ x * W.conjTranspose and observables i ↦ W * qrac_angle_observable n θ i * W.conjTranspose has qrac_average_bias n (2^(n-2)) equal to Real.sqrt (1 - 2/n).
-/

namespace QracAngle
open Finset

theorem L_single (n : ℕ) (i : Fin n) : L n (Pi.single i 1) = qrac_clifford_generator n i := by
  unfold L
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_smul]
  · intro h; exact absurd (mem_univ i) h

theorem dot_single (n : ℕ) (a : Fin n → ℂ) (i : Fin n) :
    ∑ j : Fin n, a j * (Pi.single i (1:ℂ) : Fin n → ℂ) j = a i := by
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro h; exact absurd (mem_univ i) h

theorem dot_single' (n : ℕ) (a : Fin n → ℂ) (i : Fin n) :
    ∑ j : Fin n, (Pi.single i (1:ℂ) : Fin n → ℂ) j * a j = a i := by
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same, one_mul]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj, zero_mul]
  · intro h; exact absurd (mem_univ i) h

noncomputable def Dm (n : ℕ) (i : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal (QracBias.chi i)

theorem chi_sq {n : ℕ} (i : Fin n) (x : Fin n → Bool) : QracBias.chi i x * QracBias.chi i x = 1 := by
  unfold QracBias.chi; split_ifs <;> norm_num

theorem D_sq (n : ℕ) (i : Fin n) : Dm n i * Dm n i = 1 := by
  unfold Dm
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext x; exact chi_sq i x

theorem D_C (n : ℕ) (i : Fin n) : qrac_parity_operator n * Dm n i = Dm n i * qrac_parity_operator n := by
  rw [C_eq]; unfold Dm
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext x; ring

theorem D_gen (n : ℕ) (i j : Fin n) : Dm n i * qrac_clifford_generator n j * Dm n i =
    if j = i then -qrac_clifford_generator n j else qrac_clifford_generator n j := by
  ext y x
  unfold Dm
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, QracCanon.gen_apply]
  have hc := chi_sq i x
  by_cases h : y = Function.update x j (!(x j))
  · rw [if_pos h, h, QracBias.chi_flip]
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj, Matrix.neg_apply, QracCanon.gen_apply, if_pos rfl]
      linear_combination (-(QracCanon.sgn j x)) * hc
    · rw [if_neg hj, if_neg hj, QracCanon.gen_apply, if_pos rfl]
      linear_combination (QracCanon.sgn j x) * hc
  · rw [if_neg h]
    by_cases hj : j = i
    · rw [if_pos hj, Matrix.neg_apply, QracCanon.gen_apply, if_neg h]; ring
    · rw [if_neg hj, QracCanon.gen_apply, if_neg h]; ring

theorem D_L (n : ℕ) (i : Fin n) (a : Fin n → ℂ) :
    Dm n i * L n a * Dm n i = L n a - (2 * a i) • L n (Pi.single i 1) := by
  rw [L_single]
  unfold L
  rw [Finset.mul_sum, Finset.sum_mul]
  have e : ∀ j : Fin n, Dm n i * (a j • qrac_clifford_generator n j) * Dm n i =
      a j • qrac_clifford_generator n j - (if j = i then (2 * a j) • qrac_clifford_generator n j else 0) := by
    intro j
    rw [mul_smul_comm, smul_mul_assoc, D_gen]
    by_cases hj : j = i
    · rw [if_pos hj, if_pos hj]; module
    · rw [if_neg hj, if_neg hj, sub_zero]
  rw [sum_congr rfl fun j _ => e j, sum_sub_distrib, sum_ite_eq' univ i]
  simp

theorem dpdp (n : ℕ) (Q1 Q2 T R Cc D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (c s : ℂ)
    (hD : D * D = 1) (h1 : Q1 * Q1 = 1) (h2 : Q2 * Q2 = 1) (hc : Q1 * Q2 = Q2 * Q1)
    (hD1 : D * Q1 * D = Q1 - (2 * c) • T) (hD2 : D * Q2 * D = Q2 - (2 * s) • R)
    (hQR : Q1 * R = R * Q1 + (2 * Complex.I * c) • Cc) (hTR : T * R = Complex.I • Cc) :
    D * ((1/4 : ℂ) • ((1 + Q1) * (1 + Q2))) * D * ((1/4 : ℂ) • ((1 + Q1) * (1 + Q2))) =
      (1/4 : ℂ) • ((1 + Q1) * (1 + Q2)) - s • (R * ((1/4 : ℂ) • ((1 + Q1) * (1 + Q2)))) -
        c • (T * ((1/4 : ℂ) • ((1 + Q1) * (1 + Q2)))) := by
  have hQ1P : Q1 * ((1/4 : ℂ) • ((1 + Q1) * (1 + Q2))) = (1/4 : ℂ) • ((1 + Q1) * (1 + Q2)) := by
    have e2 : Q1 * (1 + Q1) = 1 + Q1 := by rw [mul_add, mul_one, h1, add_comm]
    rw [mul_smul_comm, ← mul_assoc, e2]
  have hQ2P : Q2 * ((1/4 : ℂ) • ((1 + Q1) * (1 + Q2))) = (1/4 : ℂ) • ((1 + Q1) * (1 + Q2)) := by
    have e1 : Q2 * (1 + Q1) = (1 + Q1) * Q2 := by rw [mul_add, add_mul, mul_one, one_mul, hc]
    have e2 : Q2 * (1 + Q2) = 1 + Q2 := by rw [mul_add, mul_one, h2, add_comm]
    rw [mul_smul_comm, ← mul_assoc, e1, mul_assoc, e2]
  have hDPD : D * ((1/4 : ℂ) • ((1 + Q1) * (1 + Q2))) * D =
      (1/4 : ℂ) • ((1 + Q1 - (2 * c) • T) * (1 + Q2 - (2 * s) • R)) := by
    have e : D * ((1 + Q1) * (1 + Q2)) * D = (D * (1 + Q1) * D) * (D * (1 + Q2) * D) := by
      calc D * ((1 + Q1) * (1 + Q2)) * D = D * (1 + Q1) * (1 * (1 + Q2)) * D := by
            rw [one_mul]; simp only [mul_assoc]
        _ = D * (1 + Q1) * (D * D * (1 + Q2)) * D := by rw [hD]
        _ = _ := by simp only [mul_assoc]
    have e1 : D * (1 + Q1) * D = 1 + Q1 - (2 * c) • T := by
      rw [mul_add, add_mul, mul_one, hD, hD1]; abel
    have e2 : D * (1 + Q2) * D = 1 + Q2 - (2 * s) • R := by
      rw [mul_add, add_mul, mul_one, hD, hD2]; abel
    rw [mul_smul_comm, smul_mul_assoc, e, e1, e2]
  generalize hP : (1/4 : ℂ) • ((1 + Q1) * (1 + Q2)) = P at hQ1P hQ2P hDPD ⊢
  have s3 : (1 + Q2 - (2 * s) • R) * P = (2:ℂ) • P - (2 * s) • (R * P) := by
    rw [sub_mul, add_mul, one_mul, hQ2P, smul_mul_assoc]; module
  have s4a : Q1 * (R * P) = R * P + (2 * Complex.I * c) • (Cc * P) := by
    rw [← mul_assoc, hQR, add_mul, mul_assoc, hQ1P, smul_mul_assoc]
  have s4b : T * (R * P) = Complex.I • (Cc * P) := by rw [← mul_assoc, hTR, smul_mul_assoc]
  have s4 : (1 + Q1 - (2 * c) • T) * ((2:ℂ) • P - (2 * s) • (R * P)) =
      (4:ℂ) • (P - s • (R * P) - c • (T * P)) := by
    simp only [sub_mul, add_mul, one_mul, mul_sub, mul_smul_comm, smul_mul_assoc, hQ1P, s4a, s4b]
    module
  rw [hDPD, smul_mul_assoc, mul_assoc, s3, s4, smul_smul]; norm_num

theorem C_L_assoc (n : ℕ) (a : Fin n → ℂ) (X : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    qrac_parity_operator n * (L n a * X) = -(L n a * (qrac_parity_operator n * X)) := by
  rw [← mul_assoc, C_L, neg_mul, mul_assoc]

theorem triple_diag (n : ℕ) (a b c : Fin n → ℂ) (x : Fin n → Bool) : (L n a * L n b * L n c) x x = 0 := by
  apply odd_diag
  simp only [mul_assoc, C_L_assoc, C_L, mul_neg, neg_neg]

theorem DPDP (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) (i : Fin n) :
    Dm n i * qrac_angle_projector n θ * Dm n i * qrac_angle_projector n θ =
      qrac_angle_projector n θ -
        sv n θ i • ((Complex.I • (L n (Pi.single i 1) * qrac_parity_operator n)) * qrac_angle_projector n θ) -
        cv n θ i • (L n (Pi.single i 1) * qrac_angle_projector n θ) := by
  obtain ⟨h1, h2, h3⟩ := rels n hn θ hθ
  obtain ⟨q1, q2⟩ := Q_rels n hn θ hθ
  rw [proj_eq]
  refine dpdp n _ _ _ _ (qrac_parity_operator n) _ _ _ (D_sq n i) h1 q1 q2 (D_L n i _) ?_ ?_ ?_
  · have e : Dm n i * (L n (sv n θ) * qrac_parity_operator n) * Dm n i =
        (Dm n i * L n (sv n θ) * Dm n i) * qrac_parity_operator n := by
      simp only [mul_assoc]; rw [D_C]
    rw [mul_smul_comm, smul_mul_assoc, e, D_L, sub_mul, smul_mul_assoc]
    module
  · have a1 : L n (cv n θ) * L n (Pi.single i 1) =
        -(L n (Pi.single i 1) * L n (cv n θ)) + (2 * cv n θ i) • 1 := by
      have := L_anti n (cv n θ) (Pi.single i 1)
      rw [dot_single] at this
      rw [← this]; abel
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, a1, mul_assoc (L n (Pi.single i 1)) (qrac_parity_operator n),
      C_L, add_mul, neg_mul, smul_mul_assoc, one_mul, mul_neg, mul_assoc]
    module
  · have hee : L n (Pi.single i 1) * L n (Pi.single i 1) = 1 := by
      rw [L_single, qrac_clifford_generator_mul_self]
    rw [mul_smul_comm, ← mul_assoc, hee, one_mul]

theorem P_expand (n : ℕ) (θ : Fin n → ℝ) : qrac_angle_projector n θ =
    (1/4 : ℂ) • (1 + L n (cv n θ) + Complex.I • (L n (sv n θ) * qrac_parity_operator n) +
        Complex.I • (L n (cv n θ) * L n (sv n θ) * qrac_parity_operator n)) := by
  rw [proj_eq]; congr 1
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, mul_smul_comm, mul_assoc]; abel

theorem TP_diag (n : ℕ) (θ : Fin n → ℝ) (i : Fin n) (x : Fin n → Bool) :
    (L n (Pi.single i 1) * qrac_angle_projector n θ) x x =
      (1/4 : ℂ) * (cv n θ i + Complex.I * sv n θ i * par x) := by
  have t1 : (L n (Pi.single i 1) * (L n (sv n θ) * qrac_parity_operator n)) x x = sv n θ i * par x := by
    rw [← mul_assoc, mulC_diag, LL_diag, dot_single']
  have t2 : (L n (Pi.single i 1) * (L n (cv n θ) * L n (sv n θ) * qrac_parity_operator n)) x x = 0 := by
    rw [← mul_assoc, ← mul_assoc, mulC_diag, triple_diag, zero_mul]
  rw [P_expand, mul_smul_comm, Matrix.smul_apply, mul_add, mul_add, mul_add, mul_one, mul_smul_comm,
    mul_smul_comm]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [L_diag, LL_diag, dot_single', t1, t2]; ring

theorem CP (n : ℕ) (θ : Fin n → ℝ) : qrac_parity_operator n * qrac_angle_projector n θ =
    (1/4 : ℂ) • (qrac_parity_operator n - L n (cv n θ) * qrac_parity_operator n - Complex.I • L n (sv n θ) +
      Complex.I • (L n (cv n θ) * L n (sv n θ))) := by
  rw [P_expand, mul_smul_comm]; congr 1
  rw [mul_add, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm]
  have a2 : qrac_parity_operator n * (L n (sv n θ) * qrac_parity_operator n) = -L n (sv n θ) := by
    rw [← mul_assoc, C_L, neg_mul, mul_assoc, C_sq, mul_one]
  have a3 : qrac_parity_operator n * (L n (cv n θ) * L n (sv n θ) * qrac_parity_operator n) =
      L n (cv n θ) * L n (sv n θ) := by
    simp only [mul_assoc, C_L_assoc, C_sq, mul_one, mul_neg, neg_neg]
  rw [C_L, a2, a3]; module

theorem RP_diag (n : ℕ) (θ : Fin n → ℝ) (i : Fin n) (x : Fin n → Bool) :
    ((Complex.I • (L n (Pi.single i 1) * qrac_parity_operator n)) * qrac_angle_projector n θ) x x =
      (1/4 : ℂ) * (sv n θ i - Complex.I * cv n θ i * par x) := by
  have t1 : (L n (Pi.single i 1) * (L n (cv n θ) * qrac_parity_operator n)) x x = cv n θ i * par x := by
    rw [← mul_assoc, mulC_diag, LL_diag, dot_single']
  have t2 : (L n (Pi.single i 1) * (L n (cv n θ) * L n (sv n θ))) x x = 0 := by
    rw [← mul_assoc, triple_diag]
  rw [smul_mul_assoc, mul_assoc, CP, mul_smul_comm, Matrix.smul_apply, Matrix.smul_apply, mul_add, mul_sub,
    mul_sub, mul_smul_comm, mul_smul_comm]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mulC_diag, L_diag, t1, LL_diag, dot_single', t2]
  linear_combination (-(sv n θ i) / 4) * Complex.I_mul_I

theorem cs_sq (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (i : Fin n) :
    cv n θ i * cv n θ i + sv n θ i * sv n θ i = 2 / (n:ℂ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq : Real.sqrt (2/(n:ℝ)) * Real.sqrt (2/(n:ℝ)) = 2/(n:ℝ) := Real.mul_self_sqrt (by positivity)
  have r : (Real.sqrt (2/(n:ℝ)) * Real.cos (θ i)) * (Real.sqrt (2/(n:ℝ)) * Real.cos (θ i)) +
      (Real.sqrt (2/(n:ℝ)) * Real.sin (θ i)) * (Real.sqrt (2/(n:ℝ)) * Real.sin (θ i)) = 2/(n:ℝ) := by
    linear_combination ((Real.cos (θ i))^2 + (Real.sin (θ i))^2) * hq + (2/(n:ℝ)) * Real.sin_sq_add_cos_sq (θ i)
  have r' := congrArg (fun t : ℝ => (t : ℂ)) r
  push_cast at r'
  unfold cv sv
  push_cast
  linear_combination r'

theorem pdp_diag (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) (i : Fin n) (x : Fin n → Bool) :
    (qrac_angle_projector n θ * Dm n i * qrac_angle_projector n θ) x x =
      (1/4 : ℂ) * (1 - 2/(n:ℂ)) * QracBias.chi i x := by
  have e : qrac_angle_projector n θ * Dm n i * qrac_angle_projector n θ =
      Dm n i * (Dm n i * qrac_angle_projector n θ * Dm n i * qrac_angle_projector n θ) := by
    simp only [← mul_assoc]; rw [D_sq, one_mul]
  rw [e, DPDP n hn θ hθ]
  unfold Dm
  rw [Matrix.diagonal_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, proj_diag n hn θ hθ, TP_diag, RP_diag]
  linear_combination (-(1/4) * QracBias.chi i x) * cs_sq n hn θ i

theorem state_trace_mul (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) (x : Fin n → Bool)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (qrac_angle_state n θ x * A).trace =
      4 * (qrac_angle_projector n θ * A * qrac_angle_projector n θ) x x := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, qrac_angle_state,
    proj_star n hn θ hθ, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem point_trace (n : ℕ) (hn : 4 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ)
    (W : Matrix (Fin (2^(n-2))) (Fin n → Bool) ℂ)
    (h2 : W.conjTranspose * W = qrac_angle_projector n θ) (i : Fin n) (x : Fin n → Bool) :
    ((W * qrac_angle_state n θ x * W.conjTranspose) *
      (W * qrac_angle_observable n θ i * W.conjTranspose)).trace =
      ((Real.sqrt (1 - 2/(n:ℝ)) : ℝ) : ℂ) * QracBias.chi i x := by
  have hP := proj_idem n (by omega) θ hθ
  have e1 : ((W * qrac_angle_state n θ x * W.conjTranspose) *
      (W * qrac_angle_observable n θ i * W.conjTranspose)).trace =
      (qrac_angle_state n θ x * (qrac_angle_projector n θ * qrac_angle_observable n θ i *
        qrac_angle_projector n θ)).trace := by
    rw [← h2]
    calc ((W * qrac_angle_state n θ x * W.conjTranspose) *
          (W * qrac_angle_observable n θ i * W.conjTranspose)).trace
        = (W * (qrac_angle_state n θ x * W.conjTranspose *
            (W * qrac_angle_observable n θ i * W.conjTranspose))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((qrac_angle_state n θ x * W.conjTranspose *
            (W * qrac_angle_observable n θ i * W.conjTranspose)) * W).trace :=
          Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e1, state_trace_mul n (by omega) θ hθ]
  have e2 : qrac_angle_projector n θ * (qrac_angle_projector n θ * qrac_angle_observable n θ i *
      qrac_angle_projector n θ) * qrac_angle_projector n θ =
      ((1 / Real.sqrt (1 - 2/(n:ℝ)) : ℝ) : ℂ) •
        (qrac_angle_projector n θ * Dm n i * qrac_angle_projector n θ) := by
    have hobs : qrac_angle_observable n θ i = ((1 / Real.sqrt (1 - 2/(n:ℝ)) : ℝ) : ℂ) •
        (qrac_angle_projector n θ * Dm n i * qrac_angle_projector n θ) := rfl
    rw [hobs]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    congr 1
    rw [hP, ← Matrix.mul_assoc (qrac_angle_projector n θ) (qrac_angle_projector n θ), hP,
      ← Matrix.mul_assoc (qrac_angle_projector n θ) (qrac_angle_projector n θ), hP]
  rw [e2, Matrix.smul_apply, pdp_diag n (by omega) θ hθ, smul_eq_mul]
  have hpos : (0:ℝ) < 1 - 2/(n:ℝ) := by
    have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
    have : 2/(n:ℝ) ≤ 1/2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hdiv : (1 - 2/(n:ℝ)) / Real.sqrt (1 - 2/(n:ℝ)) = Real.sqrt (1 - 2/(n:ℝ)) := Real.div_sqrt
  have hR : (1 / Real.sqrt (1 - 2/(n:ℝ))) * (1 - 2/(n:ℝ)) = Real.sqrt (1 - 2/(n:ℝ)) := by
    rw [one_div, inv_mul_eq_div]; exact hdiv
  have hC : (((1 / Real.sqrt (1 - 2/(n:ℝ)) : ℝ)) : ℂ) * (1 - 2/(n:ℂ)) =
      ((Real.sqrt (1 - 2/(n:ℝ)) : ℝ) : ℂ) := by
    conv_rhs => rw [← hR]
    push_cast
    try ring
  linear_combination (QracBias.chi i x) * hC

end QracAngle

theorem qrac_angle_strategy_average_bias (n : ℕ) (hn : 4 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ)
    (W : Matrix (Fin (2^(n-2))) (Fin n → Bool) ℂ) (h1 : W * W.conjTranspose = 1)
    (h2 : W.conjTranspose * W = qrac_angle_projector n θ) :
    qrac_average_bias n (2^(n-2)) (fun x => W * qrac_angle_state n θ x * W.conjTranspose)
      (fun i => W * qrac_angle_observable n θ i * W.conjTranspose) = Real.sqrt (1 - 2/(n:ℝ)) := by
  unfold qrac_average_bias
  have hterm : ∀ (i : Fin n) (x : Fin n → Bool),
      (if x i then (-1 : ℝ) else 1) * ((W * qrac_angle_state n θ x * W.conjTranspose *
        (W * qrac_angle_observable n θ i * W.conjTranspose)).trace).re = Real.sqrt (1 - 2/(n:ℝ)) := by
    intro i x
    rw [QracAngle.point_trace n hn θ hθ W h2 i x]
    unfold QracBias.chi
    cases x i <;> simp
  simp only [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, nsmul_eq_mul]
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast
  field_simp
