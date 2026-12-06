import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoTypeAsymmetryGood
import AFTD.Kb.GameTheoryEconomics.TwoTypeWeight
import AFTD.Kb.GameTheoryEconomics.TwoTypeBaseWeight
import AFTD.Kb.Tcs.G

/-!
# two_type_total_weight

Topic: fair_division   Node: abe58a8e761e

Provenance: formalization of a published result. Source: arXiv:2612.06238, Observation 2.1

For any natural number l : ℕ, the sum of two_type_weight l g over all goods g : TwoTypeAsymmetryGood l equals (2^(l + 2) - 2 : ℝ) * two_type_base_weight l.
-/

open scoped BigOperators

lemma two_type_total_weight_geom_sum (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 : ℝ) ^ i = 2 ^ n - 1 := by
  have h : (2 : ℝ) ≠ 1 := by norm_num
  have := geom_sum_eq h n
  linarith

lemma two_type_total_weight_id_mul_pow (n : ℕ) :
    ∑ i ∈ Finset.range n, (i : ℝ) * 2 ^ i = ((n : ℝ) - 2) * 2 ^ n + 2 := by
  induction' n with n ih
  · simp
  · rw [Finset.sum_range_succ, ih]
    push_cast
    ring

lemma two_type_total_weight_sum_inter (l : ℕ) :
    ∑ k ∈ Finset.range l, (3 * 2^k : ℝ) * (24 * ((l : ℝ) - (k : ℝ)) - 8) =
    120 * 2^l - 72 * (l : ℝ) - 120 := by
  have h1 : (72 * (l : ℝ) - 24) * (∑ k ∈ Finset.range l, (2 : ℝ) ^ k) -
      72 * (∑ k ∈ Finset.range l, (k : ℝ) * 2 ^ k) =
      ∑ k ∈ Finset.range l, (3 * 2^k : ℝ) * (24 * ((l : ℝ) - (k : ℝ)) - 8) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [← h1, two_type_total_weight_id_mul_pow, two_type_total_weight_geom_sum]
  ring

lemma two_type_total_weight_sum_main (l : ℕ) :
    ∑ k ∈ Finset.range (l + 1), (2 : ℝ) ^ k * (48 * (k : ℝ) + 18) =
    96 * 2^l * (l : ℝ) - 60 * 2^l + 78 := by
  have h1 : (48 : ℝ) * (∑ k ∈ Finset.range (l + 1), (k : ℝ) * 2 ^ k) +
      18 * (∑ k ∈ Finset.range (l + 1), (2 : ℝ) ^ k) =
      ∑ k ∈ Finset.range (l + 1), (2 : ℝ) ^ k * (48 * (k : ℝ) + 18) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [← h1, two_type_total_weight_id_mul_pow, two_type_total_weight_geom_sum]
  push_cast
  ring

lemma two_type_total_weight_step1 (l : ℕ) :
    ∑ g : TwoTypeAsymmetryGood l, two_type_weight l g =
    (two_type_weight l TwoTypeAsymmetryGood.top_filler) +
    ((∑ x : (k : Fin l) × Fin (3 * 2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.intermediate_filler x.1 x.2)) +
    ((∑ x : Fin (2 ^ l), two_type_weight l (TwoTypeAsymmetryGood.bottom_filler x)) +
    ((∑ x : (k : Fin (l + 1)) × Fin (3 * 2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.average_item x.1 x.2)) +
    ((∑ x : (k : Fin (l + 1)) × Fin (2 * 2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.small_item x.1 x.2)) +
    (∑ x : (k : Fin (l + 1)) × Fin (2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.large_item x.1 x.2)))))) := by
  rw [← Equiv.sum_comp (TwoTypeAsymmetryGood.proxyTypeEquiv l) (two_type_weight l)]
  repeat rw [Fintype.sum_sum_type]
  congr 1
  · exact Fintype.sum_unique (fun x : Unit => two_type_weight l (TwoTypeAsymmetryGood.proxyTypeEquiv l (Sum.inl x)))

lemma two_type_total_weight_step2 (l : ℕ) :
    (∑ x : (k : Fin l) × Fin (3 * 2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.intermediate_filler x.1 x.2)) =
    ∑ k ∈ Finset.range l, (3 * 2^k : ℝ) * (24 * ((l : ℝ) - (k : ℝ)) - 8) := by
  rw [Fintype.sum_sigma]
  have h (k : Fin l) : ∑ x : Fin (3 * 2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.intermediate_filler k x) =
      (3 * 2^k.val : ℝ) * (24 * ((l : ℝ) - (k.val : ℝ)) - 8) := by
    dsimp [two_type_weight]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  simp_rw [h]
  exact Fin.sum_univ_eq_sum_range (fun k => (3 * 2^k : ℝ) * (24 * ((l : ℝ) - (k : ℝ)) - 8)) l

lemma two_type_total_weight_step3 (l : ℕ) :
    (∑ x : Fin (2 ^ l), two_type_weight l (TwoTypeAsymmetryGood.bottom_filler x)) =
    (2 ^ l : ℝ) * 8 := by
  dsimp [two_type_weight]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; rfl

lemma two_type_total_weight_step456 (l : ℕ) :
    (∑ x : (k : Fin (l + 1)) × Fin (3 * 2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.average_item x.1 x.2)) +
    ((∑ x : (k : Fin (l + 1)) × Fin (2 * 2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.small_item x.1 x.2)) +
    (∑ x : (k : Fin (l + 1)) × Fin (2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.large_item x.1 x.2))) =
    ∑ k ∈ Finset.range (l + 1), (2 : ℝ) ^ k * (48 * (k : ℝ) + 18) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sigma]
  have h_avg (k : Fin (l + 1)) : ∑ x : Fin (3 * 2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.average_item k x) =
      (3 * 2^k.val : ℝ) * (8 * (k.val : ℝ) + 3) := by
    dsimp [two_type_weight]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have h_small (k : Fin (l + 1)) : ∑ x : Fin (2 * 2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.small_item k x) =
      (2 * 2^k.val : ℝ) * (8 * (k.val : ℝ) + 2) := by
    dsimp [two_type_weight]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  have h_large (k : Fin (l + 1)) : ∑ x : Fin (2 ^ k.val),
      two_type_weight l (TwoTypeAsymmetryGood.large_item k x) =
      (2^k.val : ℝ) * (8 * (k.val : ℝ) + 5) := by
    dsimp [two_type_weight]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; rfl
  simp_rw [h_avg, h_small, h_large]
  rw [Fin.sum_univ_eq_sum_range (fun k => (3 * 2^k : ℝ) * (8 * (k : ℝ) + 3)) (l + 1),
      Fin.sum_univ_eq_sum_range (fun k => (2 * 2^k : ℝ) * (8 * (k : ℝ) + 2)) (l + 1),
      Fin.sum_univ_eq_sum_range (fun k => (2^k : ℝ) * (8 * (k : ℝ) + 5)) (l + 1)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Total base weight of all goods in the instance equals n * W. -/
theorem two_type_total_weight (l : ℕ) :
    ∑ g : TwoTypeAsymmetryGood l, two_type_weight l g = (2^(l + 2) - 2 : ℝ) * two_type_base_weight l := by
  rw [two_type_total_weight_step1]
  rw [two_type_total_weight_step2]
  rw [two_type_total_weight_step3]
  rw [two_type_total_weight_step456]
  rw [two_type_total_weight_sum_inter]
  rw [two_type_total_weight_sum_main]
  dsimp [two_type_weight, two_type_base_weight]
  have hpow : (2 : ℝ)^(l + 2) = 4 * (2 : ℝ)^l := by
    rw [pow_add]
    norm_num
    ring
  rw [hpow]
  ring
