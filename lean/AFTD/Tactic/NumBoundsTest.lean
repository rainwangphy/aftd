import AFTD.Tactic.NumBounds

/-!
# Tests for `num_bounds` and `num_ineq`

Not imported by `AFTD.lean`; check it with
`lake env lean AFTD/Tactic/NumBoundsTest.lean` after `lake build AFTD.Tactic.NumBounds`.
-/

open Real

/-! ## Square roots and real powers -/

theorem t_sqrt_hi : √2 < 1.4143 := by num_ineq
theorem t_sqrt_lo : (1.4142 : ℝ) < √2 := by num_ineq
theorem t_sqrt_sum : √2 + √3 < √10 := by num_ineq
example : (2 : ℝ) ^ ((1 : ℝ) / 3) < 1.26 := by num_ineq
example : (100 / 3433 : ℝ) ^ ((1 : ℝ) / 2) > 0.17067 := by num_ineq
example : (1 / 3 : ℝ) ^ (-(1 : ℝ) / 2) < 1.7321 := by num_ineq
example : (7 : ℝ) ^ ((37 : ℝ) / 100) > 2.05 := by num_ineq
example : (5 : ℝ) ^ (2.5 : ℝ) < 55.91 := by num_ineq
example : 1 / √2 < 0.7072 := by num_ineq
example : √2 * √3 < 2.4495 := by num_ineq
example : (√2) ^ 3 < 2.8285 := by num_ineq
example : √(2 + √2) > 1.8477 := by num_ineq

/-! ## A strict inequality with a gap of about 6e-6 -/

theorem t_gap : √2 + √3 < 3.14627 := by num_ineq

/-! ## `≠` and contradictions from hypotheses -/

example : √2 ≠ 1.4142 := by num_ineq
example (h : (3 : ℝ) < √2 * 2) : False := by num_ineq

/-! ## `num_bounds` by itself, at a chosen precision -/

example : √2 < 1.415 := by
  num_bounds
  linarith
example : (2 : ℝ) ^ ((1 : ℝ) / 2) - √2 < 1e-25 := by
  num_bounds 40
  linarith

/-! ## After the user's own `norm_num`, and atoms in hypotheses

`norm_num` turns `√(1/3)` into `(√3)⁻¹`; the inverse is bounded as a whole. -/

example : (1 / 3 : ℝ) ^ ((1 : ℝ) / 2) + √(1 / 3) < 1.155 := by
  norm_num
  num_bounds
  linarith
example (x : ℝ) (hx : x = √2 + Real.log 2) : x < 2.1079 := by
  num_bounds
  linarith
example : √2 + 1 / 1000000 > √2 := by num_ineq

/-! ## exp, log, π -/

theorem t_exp_one : Real.exp 1 < 2.7183 := by num_ineq
example : 2.718281 < Real.exp 1 := by num_ineq
example : Real.exp (1 / 2) < 1.6488 := by num_ineq
example : Real.exp (-10) < 4.6e-5 := by num_ineq
example : Real.exp 20 > 485165195 := by num_ineq
theorem t_log_two : Real.log 2 > 0.6931 := by num_ineq
example : Real.log 3 < 1.0987 := by num_ineq
example : Real.log 1000 > 6.9077 := by num_ineq
example : Real.log (1 / 7) < -1.9459 := by num_ineq
example : Real.exp (√2) < 4.1133 := by num_ineq
example : Real.log (1 + √5) > 1.174 := by num_ineq
example : π < 3.1416 := by num_ineq
example : π ^ 2 / 6 > 1.6449 := by num_ineq

/-! ## The Hellinger refutation (2026-10-16), without hand-made bounds

`AFTD/Kb/Tcs/MutualHellingerInformationNotSubadditive.lean` proved its final
goal with ten rational bounds computed by hand at 12 digits. The definitions
are copied here so that the test needs no knowledge-base module. -/

noncomputable def mutual_f_information {X Y : Type*} [Fintype X] [Fintype Y] (f : ℝ → ℝ)
    (p : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, (∑ y', p x y') * (∑ x', p x' y) *
    f (p x y / ((∑ y', p x y') * (∑ x', p x' y)))

noncomputable def power_divergence_generator (β x : ℝ) : ℝ :=
  (x ^ β - β * x + (β - 1)) / (β * (β - 1))

set_option profiler true in
theorem mutual_hellinger_information_not_subadditive :
    ∃ (pX : Fin 2 → ℝ) (PY PZ : Fin 2 → Fin 2 → ℝ),
      (∀ x, 0 ≤ pX x) ∧ ∑ x, pX x = 1 ∧ (∀ x y, 0 ≤ PY x y) ∧ (∀ x, ∑ y, PY x y = 1) ∧
      (∀ x z, 0 ≤ PZ x z) ∧ (∀ x, ∑ z, PZ x z = 1) ∧
      mutual_f_information (power_divergence_generator (1 / 2)) (fun x y => pX x * PY x y) +
          mutual_f_information (power_divergence_generator (1 / 2)) (fun x z => pX x * PZ x z) <
        mutual_f_information (power_divergence_generator (1 / 2))
          (fun x (yz : Fin 2 × Fin 2) => pX x * PY x yz.1 * PZ x yz.2) := by
  refine ⟨![1/300, 299/300], ![![1/3, 2/3], ![1/300, 299/300]],
    ![![2/3, 1/3], ![299/300, 1/300]], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; fin_cases x <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num
  · intro x; fin_cases x <;> simp [Fin.sum_univ_two] <;> norm_num
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num
  · intro x; fin_cases x <;> simp [Fin.sum_univ_two] <;> norm_num
  · simp only [mutual_f_information, power_divergence_generator, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    num_ineq

/-! Only the standard axioms. -/

#print axioms t_sqrt_sum
#print axioms t_gap
#print axioms t_exp_one
#print axioms t_log_two
#print axioms mutual_hellinger_information_not_subadditive

/-! ## Failures say why -/

/-- the inequality is false. -/
#guard_msgs (error, substring := true) in
example : √2 > 1.4143 := by num_ineq 20

/-- not bounded: -/
#guard_msgs (error, substring := true) in
example : π * Real.cos 1 < 2 := by num_ineq 10
