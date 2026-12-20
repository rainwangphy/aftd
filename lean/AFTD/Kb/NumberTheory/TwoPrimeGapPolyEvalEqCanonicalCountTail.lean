import AFTD.Prelude
import AFTD.Kb.NumberTheory.TwoPrimeD
import AFTD.Kb.NumberTheory.EvalGapPoly
import AFTD.Kb.NumberTheory.CanonicalCount
import AFTD.Kb.NumberTheory.TwoPrimeRecurrenceSolution

/-!
# two_prime_gap_poly_eval_eq_canonical_count_tail

Topic: elementary_number_theory   Node: aad3e071a556

Provenance: formalization of a published result. Source: arXiv:2612.28014 Theorem 3.2

Let p and q be natural numbers such that p is prime, q is prime, and p ≠ q. Let α and β be natural numbers with 1 ≤ α and 1 ≤ β, and let g : Fin α → ℕ and h : Fin β → ℕ be gap functions. For any natural numbers i ≤ α and j ≤ β, evaluating the polynomial twoPrimeD p q α β i j using evalGapPoly p q with gap functions g and h equals canonicalCount p q ((List.ofFn g).drop i) ((List.ofFn h).drop j).
-/

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_eval_one
    (p q : ℕ) {α β : ℕ} (g : Fin α → ℕ) (h : Fin β → ℕ) :
    evalGapPoly p q (1 : MvPolynomial (Fin α ⊕ Fin β) ℤ) g h = 1 := by
  dsimp [evalGapPoly]
  exact map_one _

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_eval_X_inl
    (p q : ℕ) {α β : ℕ} (i : Fin α) (g : Fin α → ℕ) (h : Fin β → ℕ) :
    evalGapPoly p q (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin α ⊕ Fin β) ℤ) g h = (p : ℤ) ^ (g i) := by
  dsimp [evalGapPoly]
  exact MvPolynomial.eval_X (Sum.inl i)

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_eval_X_inr
    (p q : ℕ) {α β : ℕ} (j : Fin β) (g : Fin α → ℕ) (h : Fin β → ℕ) :
    evalGapPoly p q (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin α ⊕ Fin β) ℤ) g h = (q : ℤ) ^ (h j) := by
  dsimp [evalGapPoly]
  exact MvPolynomial.eval_X (Sum.inr j)

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_eval_add
    (p q : ℕ) {α β : ℕ} (A B : MvPolynomial (Fin α ⊕ Fin β) ℤ)
    (g : Fin α → ℕ) (h : Fin β → ℕ) :
    evalGapPoly p q (A + B) g h = evalGapPoly p q A g h + evalGapPoly p q B g h := by
  dsimp [evalGapPoly]
  exact map_add _ A B

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_eval_sub
    (p q : ℕ) {α β : ℕ} (A B : MvPolynomial (Fin α ⊕ Fin β) ℤ)
    (g : Fin α → ℕ) (h : Fin β → ℕ) :
    evalGapPoly p q (A - B) g h = evalGapPoly p q A g h - evalGapPoly p q B g h := by
  dsimp [evalGapPoly]
  exact map_sub _ A B

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_eval_mul
    (p q : ℕ) {α β : ℕ} (A B : MvPolynomial (Fin α ⊕ Fin β) ℤ)
    (g : Fin α → ℕ) (h : Fin β → ℕ) :
    evalGapPoly p q (A * B) g h = evalGapPoly p q A g h * evalGapPoly p q B g h := by
  dsimp [evalGapPoly]
  exact map_mul _ A B

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_eval_pow
    (p q : ℕ) {α β : ℕ} (A : MvPolynomial (Fin α ⊕ Fin β) ℤ) (n : ℕ)
    (g : Fin α → ℕ) (h : Fin β → ℕ) :
    evalGapPoly p q (A ^ n) g h = (evalGapPoly p q A g h) ^ n := by
  dsimp [evalGapPoly]
  exact map_pow _ A n

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_drop_nil
    {α : ℕ} (g : Fin α → ℕ) (i : ℕ) (hi : α ≤ i) :
    (List.ofFn g).drop i = [] := by
  apply List.drop_eq_nil_of_le
  rw [List.length_ofFn]
  exact hi

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_drop_cons
    {α : ℕ} (g : Fin α → ℕ) (i : ℕ) (hi : i < α) :
    (List.ofFn g).drop i = g ⟨i, hi⟩ :: (List.ofFn g).drop (i + 1) := by
  have hlen : i < (List.ofFn g).length := by
    rw [List.length_ofFn]
    exact hi
  rw [List.drop_eq_getElem_cons hlen]
  congr 1
  simp

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_D_boundary
    (p q α β i j : ℕ) (hi : α ≤ i) (hj : β ≤ j) :
    twoPrimeD p q α β i j = 1 := by
  rw [twoPrimeD.eq_def]
  simp [hi, hj]

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_D_right
    (p q α β i j : ℕ) (hi : i < α) (hj : β ≤ j) :
    twoPrimeD p q α β i j =
      MvPolynomial.X (Sum.inl ⟨i, hi⟩) * (twoPrimeD p q α β (i + 1) j) ^ p := by
  rw [twoPrimeD.eq_def]
  simp [hj, hi]

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_D_bottom
    (p q α β i j : ℕ) (hi : α ≤ i) (hj : j < β) :
    twoPrimeD p q α β i j =
      MvPolynomial.X (Sum.inr ⟨j, hj⟩) * (twoPrimeD p q α β i (j + 1)) ^ q := by
  rw [twoPrimeD.eq_def]
  have hnotj : ¬ (β ≤ j) := by omega
  simp [hnotj, hi, hj]

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_D_interior
    (p q α β i j : ℕ) (hi : i < α) (hj : j < β) :
    twoPrimeD p q α β i j =
      MvPolynomial.X (Sum.inl ⟨i, hi⟩) * (twoPrimeD p q α β (i + 1) j) ^ p +
      MvPolynomial.X (Sum.inr ⟨j, hj⟩) * (twoPrimeD p q α β i (j + 1)) ^ q -
      MvPolynomial.X (Sum.inl ⟨i, hi⟩) * MvPolynomial.X (Sum.inr ⟨j, hj⟩) *
        (twoPrimeD p q α β (i + 1) (j + 1)) ^ (p * q) := by
  rw [twoPrimeD.eq_def]
  have hnotj : ¬ (β ≤ j) := by omega
  have hnoti : ¬ (α ≤ i) := by omega
  simp [hnotj, hnoti]

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_count_cons_zero_right
    (p q : ℕ) (g h' : List ℕ) :
    canonicalCount p q g (0 :: h') = (canonicalCount p q g h') ^ q := by
  induction g with
  | nil => rw [canonicalCount.eq_3]
  | cons x g' ih =>
    cases x with
    | zero =>
      rw [canonicalCount.eq_2, ih, canonicalCount.eq_2, ← pow_mul, mul_comm, pow_mul]
    | succ x => rw [canonicalCount.eq_4]

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_count_cons_nil
    (p q : ℕ) (x : ℕ) (g' : List ℕ) :
    canonicalCount p q (x :: g') [] = (p : ℤ) ^ x * (canonicalCount p q g' []) ^ p := by
  induction x with
  | zero =>
    rw [pow_zero, one_mul, canonicalCount.eq_2]
  | succ x ih =>
    rw [canonicalCount.eq_5, ih, pow_succ]
    ring

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_count_nil_cons
    (p q : ℕ) (y : ℕ) (h' : List ℕ) :
    canonicalCount p q [] (y :: h') = (q : ℤ) ^ y * (canonicalCount p q [] h') ^ q := by
  induction y with
  | zero =>
    rw [pow_zero, one_mul, canonicalCount.eq_3]
  | succ y ih =>
    rw [canonicalCount.eq_6, ih, pow_succ]
    ring

theorem two_prime_gap_poly_eval_eq_canonical_count_tail_count_cons_cons
    (p q : ℕ) (x y : ℕ) (g' h' : List ℕ) :
    canonicalCount p q (x :: g') (y :: h') =
      (p : ℤ) ^ x * (canonicalCount p q g' (y :: h')) ^ p +
      (q : ℤ) ^ y * (canonicalCount p q (x :: g') h') ^ q -
      (p : ℤ) ^ x * (q : ℤ) ^ y * (canonicalCount p q g' h') ^ (p * q) := by
  have hrec : ∀ x y : ℕ,
      canonicalCount p q ((x + 1) :: g') ((y + 1) :: h') =
        (p : ℤ) * canonicalCount p q (x :: g') ((y + 1) :: h') +
        (q : ℤ) * canonicalCount p q ((x + 1) :: g') (y :: h') -
        (p : ℤ) * (q : ℤ) * canonicalCount p q (x :: g') (y :: h') := by
    intro a b
    exact canonicalCount.eq_7 p q a g' b h'
  have hsol := two_prime_recurrence_solution (p : ℤ) (q : ℤ)
    (fun a b => canonicalCount p q (a :: g') (b :: h')) hrec x y
  rw [hsol]
  have h0y : canonicalCount p q (0 :: g') (y :: h') = (canonicalCount p q g' (y :: h')) ^ p :=
    canonicalCount.eq_2 p q (y :: h') g'
  have hx0 : canonicalCount p q (x :: g') (0 :: h') = (canonicalCount p q (x :: g') h') ^ q :=
    two_prime_gap_poly_eval_eq_canonical_count_tail_count_cons_zero_right p q (x :: g') h'
  have h00 : canonicalCount p q (0 :: g') (0 :: h') = (canonicalCount p q g' h') ^ (p * q) := by
    rw [canonicalCount.eq_2, two_prime_gap_poly_eval_eq_canonical_count_tail_count_cons_zero_right,
        ← pow_mul, mul_comm q p]
  rw [h0y, hx0, h00]

/-- Evaluation of D_{ij} at gap variables gives the canonical count for the tail gap sequences -/
theorem two_prime_gap_poly_eval_eq_canonical_count_tail
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (g : Fin α → ℕ) (h : Fin β → ℕ)
    (i : ℕ) (hi : i ≤ α) (j : ℕ) (hj : j ≤ β) :
    evalGapPoly p q (twoPrimeD p q α β i j) g h =
      canonicalCount p q ((List.ofFn g).drop i) ((List.ofFn h).drop j) := by
  have h_ind : ∀ n i j, (α - i) + (β - j) = n → i ≤ α → j ≤ β →
      evalGapPoly p q (twoPrimeD p q α β i j) g h =
        canonicalCount p q ((List.ofFn g).drop i) ((List.ofFn h).drop j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i j hsum hi hj
      by_cases hbi : α ≤ i
      · by_cases hbj : β ≤ j
        · -- i = α, j = β
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_D_boundary p q α β i j hbi hbj]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_one]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_drop_nil g i hbi]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_drop_nil h j hbj]
          rw [canonicalCount.eq_1]
        · -- i = α, j < β
          have hj_lt : j < β := not_le.mp hbj
          have hj_step : (α - i) + (β - (j + 1)) < n := by
            omega
          have hj_le : j + 1 ≤ β := hj_lt
          have ih_j := ih ((α - i) + (β - (j + 1))) hj_step i (j + 1) rfl hi hj_le
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_D_bottom p q α β i j hbi hj_lt]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_mul]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_X_inr]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_pow]
          rw [ih_j]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_drop_nil g i hbi]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_drop_cons h j hj_lt]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_count_nil_cons]
      · have hi_lt : i < α := not_le.mp hbi
        by_cases hbj : β ≤ j
        · -- i < α, j = β
          have hi_step : (α - (i + 1)) + (β - j) < n := by
            omega
          have hi_le : i + 1 ≤ α := hi_lt
          have ih_i := ih ((α - (i + 1)) + (β - j)) hi_step (i + 1) j rfl hi_le hj
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_D_right p q α β i j hi_lt hbj]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_mul]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_X_inl]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_pow]
          rw [ih_i]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_drop_nil h j hbj]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_drop_cons g i hi_lt]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_count_cons_nil]
        · -- i < α, j < β
          have hj_lt : j < β := not_le.mp hbj
          have h1_step : (α - (i + 1)) + (β - j) < n := by omega
          have h2_step : (α - i) + (β - (j + 1)) < n := by omega
          have h3_step : (α - (i + 1)) + (β - (j + 1)) < n := by omega
          have hi_le : i + 1 ≤ α := hi_lt
          have hj_le : j + 1 ≤ β := hj_lt
          have ih1 := ih ((α - (i + 1)) + (β - j)) h1_step (i + 1) j rfl hi_le hj
          have ih2 := ih ((α - i) + (β - (j + 1))) h2_step i (j + 1) rfl hi hj_le
          have ih3 := ih ((α - (i + 1)) + (β - (j + 1))) h3_step (i + 1) (j + 1) rfl hi_le hj_le
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_D_interior p q α β i j hi_lt hj_lt]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_sub]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_add]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_mul]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_X_inl]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_pow, ih1]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_mul]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_X_inr]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_pow, ih2]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_mul]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_mul]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_X_inl]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_X_inr]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_eval_pow, ih3]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_drop_cons g i hi_lt]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_drop_cons h j hj_lt]
          rw [two_prime_gap_poly_eval_eq_canonical_count_tail_count_cons_cons]
  exact h_ind ((α - i) + (β - j)) i j rfl hi hj
