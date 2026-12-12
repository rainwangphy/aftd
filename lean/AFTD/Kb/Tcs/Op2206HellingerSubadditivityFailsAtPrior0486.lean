import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.HellingerMutualInformation

/-!
# op2206_hellinger_subadditivity_fails_at_prior_0486

Topic: information   Node: 831d167dd783

Provenance: original. Related work: OP-2206: one direction of the conjectured threshold at a prior just below p_* ≈ 0.0486065 (experiments 38696, 43045); the knowledge base previously had failure only at p = 1/300.

For X ~ Bernoulli(p) with p = 0.0486 (P(X=1) = 0.0486), Hellinger mutual-information subadditivity fails: there are finite-output channels Y, Z from X such that I(X; (Y,Z)) > I(X; Y) + I(X; Z), where I is the squared Hellinger distance between the joint law and the product of its marginals and Y, Z are conditionally independent given X.
-/

private lemma op2206_hellinger_subadditivity_fails_at_prior_0486_sq_sqrt_sub (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 = a + b - 2 * Real.sqrt (a * b) := by
  have h : (Real.sqrt a - Real.sqrt b) ^ 2
      = (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 - 2 * (Real.sqrt a * Real.sqrt b) := by ring
  rw [h, Real.sq_sqrt ha, Real.sq_sqrt hb, ← Real.sqrt_mul ha]

theorem op2206_hellinger_subadditivity_fails_at_prior_0486 :
    ¬ ∀ (Y Z : Type) [Fintype Y] [Fintype Z]
        (PY : Fin 2 → Y → ℝ) (PZ : Fin 2 → Z → ℝ),
        (∀ x y, 0 ≤ PY x y) → (∀ x, ∑ y, PY x y = 1) →
        (∀ x z, 0 ≤ PZ x z) → (∀ x, ∑ z, PZ x z = 1) →
        hellinger_mutual_information
            (fun x (yz : Y × Z) => ![1 - 486 / 10000, 486 / 10000] x * PY x yz.1 * PZ x yz.2) ≤
          hellinger_mutual_information (fun x y => ![1 - 486 / 10000, 486 / 10000] x * PY x y) +
          hellinger_mutual_information (fun x z => ![1 - 486 / 10000, 486 / 10000] x * PZ x z) := by
  intro h
  have h1 := h (Fin 2) (Fin 2)
    ![![1 - 1/10^7, 1/10^7], ![1 - 94257/10^11, 94257/10^11]]
    ![![1 - 1/10^7, 1/10^7], ![1 - 94257/10^11, 94257/10^11]]
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num)
    (by intro x; fin_cases x <;> simp [Fin.sum_univ_two])
    (by intro x y; fin_cases x <;> fin_cases y <;> norm_num)
    (by intro x; fin_cases x <;> simp [Fin.sum_univ_two])
  simp only [hellinger_mutual_information, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  repeat rw [op2206_hellinger_subadditivity_fails_at_prior_0486_sq_sqrt_sub] at h1 <;> try positivity
  num_ineq
