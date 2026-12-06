import AFTD.Prelude
import AFTD.Kb.Physics.CczFlowerRandomizedNegativity
import AFTD.Kb.Tcs.MatrixTraceNorm
import AFTD.Kb.Physics.BipartiteNegativity
import AFTD.Kb.Tcs.MatrixPosSemidefTraceNormEqTrace

/-!
# ccz_flower_zero_negativity

Topic: quantum_mechanics   Node: 95f8f9e3e930

Provenance: helper lemma. arXiv:2506.20075 Section VIII

For any m ≥ 1 petals, at gate success probability p = 0 the randomized CCZ flower state is the unentangled product state |+⟩^(2m+1), and its central-cut bipartite negativity vanishes.
-/

lemma ccz_flower_zero_negativity_card (m : ℕ) :
    Fintype.card (Fin 2 × (Fin m → Fin 2 × Fin 2)) = 2 ^ (2 * m + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have : (2 : ℕ) * 2 = 2 ^ 2 := by rfl
  rw [this, ← Nat.pow_mul, mul_comm 2 m, pow_add, pow_one, mul_comm]

open scoped ComplexOrder MatrixOrder in
lemma ccz_flower_zero_negativity_traceNorm_const {n : Type*} [Fintype n] (c : ℝ) (hc : 0 ≤ c) :
    (Matrix.of (fun (_ _ : n) => (c : ℂ))).traceNorm = (Fintype.card n : ℝ) * c := by
  have hpos : (Matrix.of (fun (_ _ : n) => (c : ℂ))).PosSemidef := by
    constructor
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      exact Complex.conj_ofReal c
    · intro x
      simp only [Matrix.of_apply]
      have h1 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (c : ℂ) * xj) =
          (c : ℂ) * (x.sum fun i xi ↦ star xi) * (x.sum fun j xj ↦ xj) := by
        simp only [Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h1]
      have hstar : (x.sum fun i xi ↦ star xi) = star (x.sum fun i xi ↦ xi) := by
        simp only [Finsupp.sum, star_sum]
      rw [hstar]
      have h_prod : (c : ℂ) * star (x.sum fun i xi ↦ xi) * (x.sum fun j xj ↦ xj) =
          (c : ℂ) * (star (x.sum fun i xi ↦ xi) * (x.sum fun j xj ↦ xj)) := by ring
      rw [h_prod]
      exact Left.mul_nonneg (Complex.zero_le_real.mpr hc) (star_mul_self_nonneg _)
  have htr := Matrix.PosSemidef.traceNorm_eq_trace hpos
  apply_fun RCLike.re at htr
  rw [RCLike.ofReal_re] at htr
  rw [htr]
  simp [Matrix.trace, Matrix.diag]

/-- At p = 0 the CCZ flower state has zero bipartite negativity across the central cut. -/
theorem ccz_flower_zero_negativity (m : ℕ) (hm : 1 ≤ m) :
    ccz_flower_randomized_negativity m 0 = 0 := by
  have _ := hm
  unfold ccz_flower_randomized_negativity
  have h_empty : (∅ : Finset (Fin m)) ∈ Finset.powerset (Finset.univ : Finset (Fin m)) :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ h_empty]
  have h_zero : (∑ x ∈ (Finset.powerset (Finset.univ : Finset (Fin m))).erase ∅,
      ((0 ^ x.card * (1 - 0) ^ (m - x.card) : ℝ) : ℂ) •
        Matrix.of (fun (x_1 y : Fin 2 × (Fin m → Fin 2 × Fin 2)) =>
          ((1 : ℂ) / (2 : ℂ) ^ (2 * m + 1)) *
          (∏ i ∈ x, if x_1.1 = 1 ∧ (x_1.2 i).1 = 1 ∧ (x_1.2 i).2 = 1 then (-1 : ℂ) else 1) *
          (∏ i ∈ x, if y.1 = 1 ∧ (y.2 i).1 = 1 ∧ (y.2 i).2 = 1 then (-1 : ℂ) else 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hx_ne : x ≠ ∅ := (Finset.mem_erase.mp hx).1
    have hc : x.card ≠ 0 := by
      intro hc0
      rw [Finset.card_eq_zero] at hc0
      exact hx_ne hc0
    have hz : (0 : ℝ) ^ x.card = 0 := zero_pow hc
    simp [hz]
  rw [h_zero, add_zero]
  have h_one : (((0 ^ (∅ : Finset (Fin m)).card * (1 - 0) ^ (m - (∅ : Finset (Fin m)).card) : ℝ) : ℂ) •
      Matrix.of (fun (x y : Fin 2 × (Fin m → Fin 2 × Fin 2)) =>
        ((1 : ℂ) / (2 : ℂ) ^ (2 * m + 1)) *
        (∏ i ∈ (∅ : Finset (Fin m)), if x.1 = 1 ∧ (x.2 i).1 = 1 ∧ (x.2 i).2 = 1 then (-1 : ℂ) else 1) *
        (∏ i ∈ (∅ : Finset (Fin m)), if y.1 = 1 ∧ (y.2 i).1 = 1 ∧ (y.2 i).2 = 1 then (-1 : ℂ) else 1))) =
      Matrix.of (fun (_ _ : Fin 2 × (Fin m → Fin 2 × Fin 2)) => (1 : ℂ) / (2 : ℂ) ^ (2 * m + 1)) := by
    ext i j
    simp
  rw [h_one]
  unfold bipartite_negativity
  have h_pt : (Matrix.of (fun (p q : Fin 2 × (Fin m → Fin 2 × Fin 2)) =>
      (Matrix.of (fun (_ _ : Fin 2 × (Fin m → Fin 2 × Fin 2)) => (1 : ℂ) / (2 : ℂ) ^ (2 * m + 1))) (q.1, p.2) (p.1, q.2))) =
      Matrix.of (fun (_ _ : Fin 2 × (Fin m → Fin 2 × Fin 2)) => (1 : ℂ) / (2 : ℂ) ^ (2 * m + 1)) := by
    ext p q
    simp
  rw [h_pt]
  have hc_eq : (1 : ℂ) / (2 : ℂ) ^ (2 * m + 1) = (((1 : ℝ) / (2 : ℝ) ^ (2 * m + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc_eq]
  have hc_nonneg : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by positivity
  rw [ccz_flower_zero_negativity_traceNorm_const _ hc_nonneg]
  rw [ccz_flower_zero_negativity_card]
  have h_cancel : ((2 : ℝ) ^ (2 * m + 1)) * ((1 : ℝ) / (2 : ℝ) ^ (2 * m + 1)) = 1 := by
    have : (2 : ℝ) ^ (2 * m + 1) ≠ 0 := by positivity
    exact mul_one_div_cancel this
  push_cast
  rw [h_cancel]
  ring
