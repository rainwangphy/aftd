import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# parallel_pool_average_wait_bound

Topic: approximation   Node: 38f428c41868

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

The start-time penalty of greedy jobs in a fixed pool is at most total pool work squared divided by its machine count. The starts may be bounded by the pool average at each step.
-/

open Finset
open scoped BigOperators Pointwise

theorem parallel_pool_average_wait_bound {n : ℕ} (P : Finset (Fin n))
    (p s : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (r : ℝ) (hr : 0 < r)
    (havg : ∀ j ∈ P, r*s j ≤ ∑ k ∈ P with k < j, p k) :
    2*(∑ j ∈ P, p j*s j) ≤ (∑ j ∈ P,p j)^2/r := by
  classical
  have hpair :
      2*(∑ j ∈ P, p j*(∑ k ∈ P with k < j, p k)) ≤ (∑ j ∈ P, p j)^2 := by
    clear havg
    induction P using induction_on_max with
    | empty => simp
    | insert a P ha ih =>
      have hn : a ∉ P := fun h => lt_irrefl _ (ha _ h)
      have hp0 : (insert a P).filter (fun k => k < a) = P := by
        ext k; simp only [mem_filter,mem_insert]; constructor
        · rintro ⟨h,h'⟩; exact h.resolve_left (ne_of_lt h')
        · exact fun h => ⟨Or.inr h, ha k h⟩
      have hpk (j) (hj : j ∈ P) : (insert a P).filter (fun k => k < j) = P.filter (fun k => k < j) := by
        simp [filter_insert,not_lt.mpr (ha j hj).le]
      rw [sum_insert hn,sum_insert hn,hp0]
      have hsum := sum_congr (s₁ := P) rfl (fun j hj => congrArg (fun S : Finset (Fin n) => p j * ∑ k ∈ S, p k) (hpk j hj))
      rw [hsum]
      nlinarith [sq_nonneg (p a)]
  have hloc (j : Fin n) (hj : j ∈ P) : (p j*s j)*r ≤ p j*(∑ k ∈ P with k < j, p k) := by
    nlinarith [mul_le_mul_of_nonneg_left (havg j hj) (hp j)]
  have hsum := sum_le_sum hloc
  rw [le_div_iff₀ hr, mul_assoc, sum_mul]
  linarith
