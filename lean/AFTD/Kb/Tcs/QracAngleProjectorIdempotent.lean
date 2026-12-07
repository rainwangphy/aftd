import AFTD.Prelude
import AFTD.Kb.Tcs.QracAngleProjector
import AFTD.Kb.Tcs.IsAngleConfig
import AFTD.Kb.Tcs.QracParityOperator
import AFTD.Kb.Tcs.QracCliffordGenerator
import AFTD.Kb.Tcs.QracCliffordGeneratorAnticommute
import AFTD.Kb.Tcs.QracCliffordGeneratorMulSelf
import AFTD.Kb.Tcs.QracCanonicalProjectorIdempotent

/-!
# qrac_angle_projector_idempotent

Topic: quantum   Node: 896e641a2823

Provenance: formalization of a published result. Source: arXiv:2612.05055, Appendix F.1, Eq. (250)-(251): P_theta is a projector

For every n ≥ 1 and every θ : Fin n → ℝ with is_angle_config n θ (that is, ∑ j, exp(2 i θ_j) = 0), the matrix qrac_angle_projector n θ is idempotent: qrac_angle_projector n θ * qrac_angle_projector n θ = qrac_angle_projector n θ.
-/

namespace QracAngle
open Finset

noncomputable def L (n : ℕ) (a : Fin n → ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin n, a i • qrac_clifford_generator n i

noncomputable def par {n : ℕ} (x : Fin n → Bool) : ℂ :=
  if Even (univ.filter (fun k : Fin n => x k = true)).card then (1:ℂ) else -1

theorem par_sq {n : ℕ} (x : Fin n → Bool) : par x * par x = 1 := by
  unfold par; split_ifs <;> norm_num

theorem par_star {n : ℕ} (x : Fin n → Bool) : star (par x) = par x := by
  unfold par; split_ifs <;> simp

theorem par_flip {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    par (Function.update x i (!(x i))) = - par x := by
  have key : (univ.filter (fun k : Fin n => Function.update x i (!(x i)) k = true)).card + 1 =
        (univ.filter (fun k : Fin n => x k = true)).card ∨
      (univ.filter (fun k : Fin n => Function.update x i (!(x i)) k = true)).card =
        (univ.filter (fun k : Fin n => x k = true)).card + 1 := by
    by_cases hx' : x i = true
    · left
      have hx := hx'
      have : univ.filter (fun k : Fin n => Function.update x i (!(x i)) k = true) =
          (univ.filter (fun k : Fin n => x k = true)).erase i := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases hk : k = i
        · subst hk; simp [hx]
        · simp [hk]
      rw [this, card_erase_of_mem (by simp [hx])]
      have : 0 < (univ.filter (fun k : Fin n => x k = true)).card :=
        card_pos.mpr ⟨i, by simp [hx]⟩
      omega
    · right
      have hx : x i = false := by simpa using hx'
      have : univ.filter (fun k : Fin n => Function.update x i (!(x i)) k = true) =
          insert i (univ.filter (fun k : Fin n => x k = true)) := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        by_cases hk : k = i
        · subst hk; simp [hx]
        · simp [hk]
      rw [this, card_insert_of_notMem (by simp [hx])]
  unfold par
  rcases key with h | h
  · rw [← h]
    by_cases he : Even (univ.filter (fun k : Fin n => Function.update x i (!(x i)) k = true)).card
    · rw [if_pos he, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr he)]; norm_num
    · rw [if_neg he, if_pos (by rw [Nat.even_add_one]; exact he)]
  · rw [h]
    by_cases he : Even (univ.filter (fun k : Fin n => x k = true)).card
    · rw [if_pos he, if_neg (by rw [Nat.even_add_one]; exact not_not.mpr he)]
    · rw [if_neg he, if_pos (by rw [Nat.even_add_one]; exact he)]; norm_num

theorem C_eq (n : ℕ) : qrac_parity_operator n = Matrix.diagonal (par : (Fin n → Bool) → ℂ) := rfl

theorem C_sq (n : ℕ) : qrac_parity_operator n * qrac_parity_operator n = 1 := by
  rw [C_eq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext x; exact par_sq x

theorem C_gen (n : ℕ) (i : Fin n) : qrac_parity_operator n * qrac_clifford_generator n i =
    -(qrac_clifford_generator n i * qrac_parity_operator n) := by
  ext y x
  rw [C_eq, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal, QracCanon.gen_apply]
  by_cases h : y = Function.update x i (!(x i))
  · rw [if_pos h, h, par_flip]; ring
  · rw [if_neg h]; ring

theorem C_L (n : ℕ) (a : Fin n → ℂ) : qrac_parity_operator n * L n a = -(L n a * qrac_parity_operator n) := by
  unfold L
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, C_gen, smul_mul_assoc, smul_neg]

theorem gen_anti (n : ℕ) (i j : Fin n) :
    qrac_clifford_generator n i * qrac_clifford_generator n j +
      qrac_clifford_generator n j * qrac_clifford_generator n i =
      if i = j then (2:ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) else 0 := by
  by_cases h : i = j
  · subst h; rw [if_pos rfl, qrac_clifford_generator_mul_self, two_smul]
  · rw [if_neg h]; exact qrac_clifford_generator_anticommute n i j h

theorem L_anti (n : ℕ) (a b : Fin n → ℂ) :
    L n a * L n b + L n b * L n a = (2 * ∑ i : Fin n, a i * b i) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  have h1 : L n a * L n b = ∑ i : Fin n, ∑ j : Fin n,
      (a i * b j) • (qrac_clifford_generator n i * qrac_clifford_generator n j) := by
    unfold L
    rw [Finset.sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm]
  have h2 : L n b * L n a = ∑ i : Fin n, ∑ j : Fin n,
      (a i * b j) • (qrac_clifford_generator n j * qrac_clifford_generator n i) := by
    unfold L
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, mul_comm (b j) (a i)]
  rw [h1, h2, ← sum_add_distrib]
  have h3 : ∀ i : Fin n, (∑ j : Fin n, (a i * b j) • (qrac_clifford_generator n i * qrac_clifford_generator n j) +
      ∑ j : Fin n, (a i * b j) • (qrac_clifford_generator n j * qrac_clifford_generator n i)) =
      (2 * (a i * b i)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    intro i
    rw [← sum_add_distrib]
    simp only [← smul_add, gen_anti]
    rw [sum_eq_single i]
    · rw [if_pos rfl, smul_smul]; congr 1; ring
    · intro j _ hj; rw [if_neg (Ne.symm hj), smul_zero]
    · intro h; exact absurd (mem_univ i) h
  rw [sum_congr rfl fun i _ => h3 i, ← sum_smul, ← mul_sum]

theorem L_symm (n : ℕ) (a : Fin n → ℂ) (x y : Fin n → Bool) : L n a x y = L n a y x := by
  unfold L
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  exact sum_congr rfl fun i _ => by rw [QracCanon.gen_symm]

theorem L_diag (n : ℕ) (a : Fin n → ℂ) (x : Fin n → Bool) : L n a x x = 0 := by
  unfold L
  simp only [Matrix.sum_apply, Matrix.smul_apply, QracCanon.gen_diag, smul_zero, sum_const_zero]

theorem LL_diag (n : ℕ) (a b : Fin n → ℂ) (x : Fin n → Bool) :
    (L n a * L n b) x x = ∑ i : Fin n, a i * b i := by
  have h := congrFun (congrFun (L_anti n a b) x) x
  have hs : (L n b * L n a) x x = (L n a * L n b) x x := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact sum_congr rfl fun y _ => by rw [L_symm n b x y, L_symm n a y x, mul_comm]
  rw [Matrix.add_apply, hs, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  linear_combination h / 2

theorem odd_diag (n : ℕ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (h : qrac_parity_operator n * A = -(A * qrac_parity_operator n)) (x : Fin n → Bool) : A x x = 0 := by
  have h' := congrFun (congrFun h x) x
  rw [C_eq, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal] at h'
  have hp := par_sq x
  have e : A x x = (par x * par x) * A x x := by rw [hp, one_mul]
  rw [e]; linear_combination (par x / 2) * h'

theorem mulC_diag (n : ℕ) (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x : Fin n → Bool) :
    (A * qrac_parity_operator n) x x = A x x * par x := by
  rw [C_eq, Matrix.mul_diagonal]

theorem gen_conjTranspose (n : ℕ) (i : Fin n) :
    (qrac_clifford_generator n i).conjTranspose = qrac_clifford_generator n i := by
  ext x y
  rw [Matrix.conjTranspose_apply, QracCanon.gen_star, QracCanon.gen_symm]

theorem C_conjTranspose (n : ℕ) : (qrac_parity_operator n).conjTranspose = qrac_parity_operator n := by
  rw [C_eq, Matrix.diagonal_conjTranspose]
  congr 1; funext x; exact par_star x

noncomputable def cv (n : ℕ) (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun i => ((Real.sqrt (2/(n:ℝ)) * Real.cos (θ i) : ℝ) : ℂ)

noncomputable def sv (n : ℕ) (θ : Fin n → ℝ) : Fin n → ℂ :=
  fun i => ((Real.sqrt (2/(n:ℝ)) * Real.sin (θ i) : ℝ) : ℂ)

theorem L_real_conjTranspose (n : ℕ) (r : Fin n → ℝ) :
    (L n (fun i => ((r i : ℝ) : ℂ))).conjTranspose = L n (fun i => ((r i : ℝ) : ℂ)) := by
  unfold L
  rw [Matrix.conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, gen_conjTranspose]
  simp

theorem proj_eq (n : ℕ) (θ : Fin n → ℝ) : qrac_angle_projector n θ =
    (1/4 : ℂ) • ((1 + L n (cv n θ)) * (1 + Complex.I • (L n (sv n θ) * qrac_parity_operator n))) := rfl

theorem angle_real (n : ℕ) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) :
    ∑ i : Fin n, Real.cos (2 * θ i) = 0 ∧ ∑ i : Fin n, Real.sin (2 * θ i) = 0 := by
  unfold is_angle_config at hθ
  have e : ∀ j : Fin n, Complex.exp (2 * Complex.I * (θ j : ℂ)) =
      ((Real.cos (2 * θ j) : ℝ) : ℂ) + ((Real.sin (2 * θ j) : ℝ) : ℂ) * Complex.I := by
    intro j
    have : 2 * Complex.I * (θ j : ℂ) = ((2 * θ j : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [e] at hθ
  have hre := congrArg Complex.re hθ
  have him := congrArg Complex.im hθ
  simp only [Complex.re_sum, Complex.im_sum, Complex.zero_re, Complex.zero_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hre him
  exact ⟨hre, him⟩

theorem dots (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) :
    (∑ i : Fin n, cv n θ i * cv n θ i = 1) ∧ (∑ i : Fin n, sv n θ i * sv n θ i = 1) ∧
      (∑ i : Fin n, cv n θ i * sv n θ i = 0) := by
  obtain ⟨hc, hs⟩ := angle_real n θ hθ
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hq : Real.sqrt (2/(n:ℝ)) * Real.sqrt (2/(n:ℝ)) = 2/(n:ℝ) := Real.mul_self_sqrt (by positivity)
  have r1 : ∑ i : Fin n, (Real.sqrt (2/(n:ℝ)) * Real.cos (θ i)) * (Real.sqrt (2/(n:ℝ)) * Real.cos (θ i)) = 1 := by
    have e : ∀ i : Fin n, (Real.sqrt (2/(n:ℝ)) * Real.cos (θ i)) * (Real.sqrt (2/(n:ℝ)) * Real.cos (θ i)) =
        1/(n:ℝ) + (1/(n:ℝ)) * Real.cos (2 * θ i) := by
      intro i; rw [Real.cos_two_mul]
      linear_combination (Real.cos (θ i))^2 * hq
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib, ← mul_sum, hc, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have r2 : ∑ i : Fin n, (Real.sqrt (2/(n:ℝ)) * Real.sin (θ i)) * (Real.sqrt (2/(n:ℝ)) * Real.sin (θ i)) = 1 := by
    have e : ∀ i : Fin n, (Real.sqrt (2/(n:ℝ)) * Real.sin (θ i)) * (Real.sqrt (2/(n:ℝ)) * Real.sin (θ i)) =
        1/(n:ℝ) - (1/(n:ℝ)) * Real.cos (2 * θ i) := by
      intro i; rw [Real.cos_two_mul]
      linear_combination (Real.sin (θ i))^2 * hq + (2/(n:ℝ)) * Real.sin_sq_add_cos_sq (θ i)
    rw [sum_congr rfl fun i _ => e i, sum_sub_distrib, ← mul_sum, hc, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have r3 : ∑ i : Fin n, (Real.sqrt (2/(n:ℝ)) * Real.cos (θ i)) * (Real.sqrt (2/(n:ℝ)) * Real.sin (θ i)) = 0 := by
    have e : ∀ i : Fin n, (Real.sqrt (2/(n:ℝ)) * Real.cos (θ i)) * (Real.sqrt (2/(n:ℝ)) * Real.sin (θ i)) =
        (1/(n:ℝ)) * Real.sin (2 * θ i) := by
      intro i; rw [Real.sin_two_mul]
      linear_combination (Real.cos (θ i) * Real.sin (θ i)) * hq
    rw [sum_congr rfl fun i _ => e i, ← mul_sum, hs, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · unfold cv; exact_mod_cast r1
  · unfold sv; exact_mod_cast r2
  · unfold cv sv; exact_mod_cast r3

theorem half_cancel (n : ℕ) (X Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (h : X + X = (2:ℂ) • Y) : X = Y := by
  rw [← two_smul ℂ X] at h
  exact smul_right_injective _ (two_ne_zero) h

/-- the three operator relations of an angle configuration -/
theorem rels (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) :
    L n (cv n θ) * L n (cv n θ) = 1 ∧ L n (sv n θ) * L n (sv n θ) = 1 ∧
      L n (sv n θ) * L n (cv n θ) = -(L n (cv n θ) * L n (sv n θ)) := by
  obtain ⟨d1, d2, d3⟩ := dots n hn θ hθ
  refine ⟨?_, ?_, ?_⟩
  · apply half_cancel; rw [L_anti, d1, mul_one]
  · apply half_cancel; rw [L_anti, d2, mul_one]
  · have h := L_anti n (cv n θ) (sv n θ)
    rw [d3, mul_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_right h

theorem Q_rels (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) :
    (Complex.I • (L n (sv n θ) * qrac_parity_operator n)) * (Complex.I • (L n (sv n θ) * qrac_parity_operator n)) = 1 ∧
    L n (cv n θ) * (Complex.I • (L n (sv n θ) * qrac_parity_operator n)) =
      (Complex.I • (L n (sv n θ) * qrac_parity_operator n)) * L n (cv n θ) := by
  obtain ⟨h1, h2, h3⟩ := rels n hn θ hθ
  constructor
  · rw [smul_mul_smul_comm, Complex.I_mul_I]
    have e : L n (sv n θ) * qrac_parity_operator n * (L n (sv n θ) * qrac_parity_operator n) = -1 := by
      calc L n (sv n θ) * qrac_parity_operator n * (L n (sv n θ) * qrac_parity_operator n)
          = L n (sv n θ) * (qrac_parity_operator n * L n (sv n θ)) * qrac_parity_operator n := by
            simp only [mul_assoc]
        _ = -(L n (sv n θ) * L n (sv n θ) * (qrac_parity_operator n * qrac_parity_operator n)) := by
            rw [C_L]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = -1 := by rw [h2, C_sq, mul_one]
    rw [e]; simp
  · rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc L n (cv n θ) * (L n (sv n θ) * qrac_parity_operator n)
        = -(-(L n (cv n θ) * L n (sv n θ))) * qrac_parity_operator n := by rw [neg_neg, mul_assoc]
      _ = -(L n (sv n θ) * L n (cv n θ)) * qrac_parity_operator n := by rw [h3]
      _ = L n (sv n θ) * (-(L n (cv n θ) * qrac_parity_operator n)) := by
          simp only [mul_neg, neg_mul, mul_assoc]
      _ = L n (sv n θ) * qrac_parity_operator n * L n (cv n θ) := by rw [← C_L, mul_assoc]

theorem two_mul_one_add (n : ℕ) (Q : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (h : Q * Q = 1) :
    (1 + Q) * (1 + Q) = (2:ℂ) • (1 + Q) := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, h, two_smul]; abel

theorem idem_of (n : ℕ) (Q1 Q2 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (h1 : Q1 * Q1 = 1) (h2 : Q2 * Q2 = 1)
    (hc : Q1 * Q2 = Q2 * Q1) :
    ((1/4 : ℂ) • ((1 + Q1) * (1 + Q2))) * ((1/4 : ℂ) • ((1 + Q1) * (1 + Q2))) = (1/4 : ℂ) • ((1 + Q1) * (1 + Q2)) := by
  have hBA : (1 + Q2) * (1 + Q1) = (1 + Q1) * (1 + Q2) := by
    simp only [add_mul, mul_add, one_mul, mul_one, hc]; abel
  have e : (1 + Q1) * (1 + Q2) * ((1 + Q1) * (1 + Q2)) = (4:ℂ) • ((1 + Q1) * (1 + Q2)) := by
    calc (1 + Q1) * (1 + Q2) * ((1 + Q1) * (1 + Q2))
        = (1 + Q1) * ((1 + Q2) * (1 + Q1)) * (1 + Q2) := by simp only [mul_assoc]
      _ = (1 + Q1) * (1 + Q1) * ((1 + Q2) * (1 + Q2)) := by rw [hBA]; simp only [mul_assoc]
      _ = (4:ℂ) • ((1 + Q1) * (1 + Q2)) := by
          rw [two_mul_one_add n Q1 h1, two_mul_one_add n Q2 h2, smul_mul_smul_comm]; norm_num
  rw [smul_mul_smul_comm, e, smul_smul]; norm_num

theorem proj_idem (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) :
    qrac_angle_projector n θ * qrac_angle_projector n θ = qrac_angle_projector n θ := by
  obtain ⟨h1, _, _⟩ := rels n hn θ hθ
  obtain ⟨q1, q2⟩ := Q_rels n hn θ hθ
  rw [proj_eq]
  exact idem_of n _ _ h1 q1 q2

theorem proj_diag (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) (x : Fin n → Bool) :
    qrac_angle_projector n θ x x = 1/4 := by
  obtain ⟨_, _, d3⟩ := dots n hn θ hθ
  rw [proj_eq]
  have e : (1 + L n (cv n θ)) * (1 + Complex.I • (L n (sv n θ) * qrac_parity_operator n)) =
      1 + L n (cv n θ) + Complex.I • (L n (sv n θ) * qrac_parity_operator n) +
        Complex.I • (L n (cv n θ) * L n (sv n θ) * qrac_parity_operator n) := by
    rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, mul_smul_comm, mul_assoc]; abel
  rw [e]
  simp only [Matrix.smul_apply, Matrix.add_apply, mulC_diag, L_diag, LL_diag, d3, Matrix.one_apply_eq,
    smul_eq_mul]
  ring

theorem proj_herm (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) :
    (qrac_angle_projector n θ).conjTranspose = qrac_angle_projector n θ := by
  obtain ⟨q1, q2⟩ := Q_rels n hn θ hθ
  have hc : (L n (cv n θ)).conjTranspose = L n (cv n θ) := L_real_conjTranspose n _
  have hs : (L n (sv n θ)).conjTranspose = L n (sv n θ) := L_real_conjTranspose n _
  have hQ2 : (Complex.I • (L n (sv n θ) * qrac_parity_operator n)).conjTranspose =
      Complex.I • (L n (sv n θ) * qrac_parity_operator n) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hs, C_conjTranspose, C_L]
    simp
  rw [proj_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_add, Matrix.conjTranspose_one, hc, hQ2]
  have hBA : (1 + Complex.I • (L n (sv n θ) * qrac_parity_operator n)) * (1 + L n (cv n θ)) =
      (1 + L n (cv n θ)) * (1 + Complex.I • (L n (sv n θ) * qrac_parity_operator n)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, q2]; abel
  rw [hBA]
  congr 1
  simp

theorem proj_star (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) (z x : Fin n → Bool) :
    star (qrac_angle_projector n θ z x) = qrac_angle_projector n θ x z := by
  have h := congrFun (congrFun (proj_herm n hn θ hθ) x) z
  rwa [Matrix.conjTranspose_apply] at h

end QracAngle

theorem qrac_angle_projector_idempotent (n : ℕ) (hn : 1 ≤ n) (θ : Fin n → ℝ) (hθ : is_angle_config n θ) :
    qrac_angle_projector n θ * qrac_angle_projector n θ = qrac_angle_projector n θ := by
  exact QracAngle.proj_idem n hn θ hθ
