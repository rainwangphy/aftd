import AFTD.Prelude
import AFTD.Kb.Physics.GeometricGibbsPrefixWeight
import AFTD.Kb.Physics.GeometricGibbs

/-!
# geometric_gibbs_prefix_weight_formula

Topic: quantum_mechanics   Node: 767f84e8b769

Provenance: helper lemma. arXiv:2610.35433

For natural numbers N and j with j ≤ N and real number q with 0 < q and q < 1, the cumulative geometric Gibbs weight geometric_gibbs_prefix_weight N q j equals (1 - q ^ j) / (1 - q ^ N).
-/

open Finset

lemma geometric_gibbs_prefix_weight_formula_sum_filter (N j : ℕ) (hj : j ≤ N) (f : ℕ → ℝ) :
    ∑ i ∈ filter (fun (i : Fin N) => (i : ℕ) < j) univ, f (i : ℕ) = ∑ k ∈ range j, f k := by
  refine Finset.sum_bij'
    (i := fun a _ => a.val)
    (j := fun b hb => ⟨b, lt_of_lt_of_le (mem_range.mp hb) hj⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_filter] at ha
    exact mem_range.mpr ha.2
  · intro b hb
    rw [mem_filter]
    refine ⟨mem_univ _, mem_range.mp hb⟩
  · intro a ha
    ext
    rfl
  · intro b hb
    rfl
  · intro a ha
    rfl

lemma geometric_gibbs_prefix_weight_formula_geom_sum (q : ℝ) (hq1 : q < 1) (j : ℕ) :
    ∑ k ∈ range j, q ^ k = (1 - q ^ j) / (1 - q) := by
  have hq_ne : q ≠ 1 := ne_of_lt hq1
  have h := geom_sum_eq hq_ne j
  rw [h]
  have h1 : q ^ j - 1 = - (1 - q ^ j) := by ring
  have h2 : q - 1 = - (1 - q) := by ring
  rw [h1, h2, neg_div_neg_eq]

lemma geometric_gibbs_prefix_weight_formula_div_mul_cancel (a b c : ℝ) (ha : a ≠ 0) : (a / b) * (c / a) = c / b := by
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [div_mul_div_comm, mul_comm a c, mul_div_mul_right c b ha]

/-- Closed-form geometric sum for cumulative Gibbs weights. -/
theorem geometric_gibbs_prefix_weight_formula (N : ℕ) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) (hj : j ≤ N) : geometric_gibbs_prefix_weight N q j = (1 - q ^ j) / (1 - q ^ N) := by
  have _ := hq0
  unfold geometric_gibbs_prefix_weight geometric_gibbs
  have h_term : ∀ i : Fin N, (1 - q) * q ^ (i : ℕ) / (1 - q ^ N) = ((1 - q) / (1 - q ^ N)) * q ^ (i : ℕ) := by
    intro i
    ring
  simp_rw [h_term]
  rw [← mul_sum]
  rw [geometric_gibbs_prefix_weight_formula_sum_filter N j hj (fun k => q ^ k)]
  rw [geometric_gibbs_prefix_weight_formula_geom_sum q hq1 j]
  have hq_sub : 1 - q ≠ 0 := by linarith
  exact geometric_gibbs_prefix_weight_formula_div_mul_cancel (1 - q) (1 - q ^ N) (1 - q ^ j) hq_sub
