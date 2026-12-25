import AFTD.Prelude
import AFTD.Kb.Tcs.PolyFibreTripleSum
import AFTD.Kb.Tcs.PolyFibrePairSum

/-!
# poly_fibre_pair_sum_le_schur

Topic: combinatorics   Node: 3af13c9f250b

Provenance: formalization of a published result. Source: arXiv:2612.38702 Lemma 1(3)

For every nonnegative real (n+1)-dimensional matrix A of order 3 whose fibres in the last coordinate sum to 1, 4 * poly_fibre_pair_sum A ≤ (3 : ℝ) ^ n + 9 * poly_fibre_triple_sum A.
-/

def poly_fibre_pair_sum_le_schur_expr (a b c : ℝ) : ℝ :=
  a * (a - b) * (a - c) + b * (b - a) * (b - c) + c * (c - a) * (c - b)

lemma poly_fibre_pair_sum_le_schur_expr_eq (a b c : ℝ) :
    poly_fibre_pair_sum_le_schur_expr a b c = (a - b) ^ 2 * (a + b - c) + c * (a - c) * (b - c) := by
  dsimp [poly_fibre_pair_sum_le_schur_expr]
  ring

lemma poly_fibre_pair_sum_le_schur_of_le {a b c : ℝ} (hba : b ≤ a) (hcb : c ≤ b) (hc0 : 0 ≤ c) :
    0 ≤ poly_fibre_pair_sum_le_schur_expr a b c := by
  rw [poly_fibre_pair_sum_le_schur_expr_eq]
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ a + b - c := by linarith
  have h3 : 0 ≤ (a - b) ^ 2 * (a + b - c) := mul_nonneg h1 h2
  have h4 : 0 ≤ a - c := by linarith
  have h5 : 0 ≤ b - c := by linarith
  have h6 : 0 ≤ c * (a - c) := mul_nonneg hc0 h4
  have h7 : 0 ≤ c * (a - c) * (b - c) := mul_nonneg h6 h5
  linarith

lemma poly_fibre_pair_sum_le_schur_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ poly_fibre_pair_sum_le_schur_expr a b c := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · have : poly_fibre_pair_sum_le_schur_expr a b c = poly_fibre_pair_sum_le_schur_expr c b a := by
        dsimp [poly_fibre_pair_sum_le_schur_expr]; ring
      rw [this]; exact poly_fibre_pair_sum_le_schur_of_le hbc hab ha
    · rcases le_total a c with hac | hca
      · have : poly_fibre_pair_sum_le_schur_expr a b c = poly_fibre_pair_sum_le_schur_expr b c a := by
          dsimp [poly_fibre_pair_sum_le_schur_expr]; ring
        rw [this]; exact poly_fibre_pair_sum_le_schur_of_le hcb hac ha
      · have : poly_fibre_pair_sum_le_schur_expr a b c = poly_fibre_pair_sum_le_schur_expr b a c := by
          dsimp [poly_fibre_pair_sum_le_schur_expr]; ring
        rw [this]; exact poly_fibre_pair_sum_le_schur_of_le hab hca hc
  · rcases le_total a c with hac | hca
    · have : poly_fibre_pair_sum_le_schur_expr a b c = poly_fibre_pair_sum_le_schur_expr c a b := by
        dsimp [poly_fibre_pair_sum_le_schur_expr]; ring
      rw [this]; exact poly_fibre_pair_sum_le_schur_of_le hac hba hb
    · rcases le_total b c with hbc | hcb
      · have : poly_fibre_pair_sum_le_schur_expr a b c = poly_fibre_pair_sum_le_schur_expr a c b := by
          dsimp [poly_fibre_pair_sum_le_schur_expr]; ring
        rw [this]; exact poly_fibre_pair_sum_le_schur_of_le hca hbc hb
      · exact poly_fibre_pair_sum_le_schur_of_le hba hcb hc

lemma poly_fibre_pair_sum_le_schur_fibre_ineq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    4 * (a * b + b * c + c * a) ≤ 1 + 9 * (a * b * c) := by
  have hid : 1 + 9 * (a * b * c) - 4 * (a * b + b * c + c * a) = poly_fibre_pair_sum_le_schur_expr a b c := by
    have h1 : 1 + 9 * (a * b * c) - 4 * (a * b + b * c + c * a) =
      (a + b + c) ^ 3 + 9 * a * b * c - 4 * (a + b + c) * (a * b + b * c + c * a) := by
      rw [hsum]; ring
    have h2 : (a + b + c) ^ 3 + 9 * a * b * c - 4 * (a + b + c) * (a * b + b * c + c * a) =
      poly_fibre_pair_sum_le_schur_expr a b c := by
      dsimp [poly_fibre_pair_sum_le_schur_expr]; ring
    rw [h1, h2]
  have hpos := poly_fibre_pair_sum_le_schur_nonneg ha hb hc
  linarith

/-- Schur's inequality of degree 3 applied to each fibre gives an upper bound on the pair-sum in terms of the triple-sum. -/
theorem poly_fibre_pair_sum_le_schur {n : ℕ} (A : (Fin (n + 1) → Fin 3) → ℝ)
    (hnonneg : ∀ α, 0 ≤ A α)
    (hline : ∀ β : Fin n → Fin 3, A (Fin.snoc β (0 : Fin 3)) + A (Fin.snoc β (1 : Fin 3)) + A (Fin.snoc β (2 : Fin 3)) = 1) :
    4 * poly_fibre_pair_sum A ≤ (3 : ℝ) ^ n + 9 * poly_fibre_triple_sum A := by
  dsimp [poly_fibre_pair_sum, poly_fibre_triple_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  have hcard : (3 : ℝ) ^ n = ∑ _β : Fin n → Fin 3, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    rfl
  rw [hcard, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro β _
  exact poly_fibre_pair_sum_le_schur_fibre_ineq
    (hnonneg (Fin.snoc β 0))
    (hnonneg (Fin.snoc β 1))
    (hnonneg (Fin.snoc β 2))
    (hline β)
