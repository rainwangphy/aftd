import AFTD.Prelude
import AFTD.Kb.Tcs.ParallelPoolAverageWaitBound

/-!
# water_filling_two_pool_crude_prefix

Topic: approximation   Node: a8b1dc7c1277

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

A size-independent bound for the two-pool prefix cost. Both pools must contain at least a third of all machines.
-/

open Finset
open scoped BigOperators Pointwise
private theorem water_filling_two_pool_crude_prefix_pool_strip {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (M : Fin n → Fin m) (P : Finset (Fin n)) (R : Finset (Fin m))
    (k : Fin n) :
    (∑ i ∈ R, ∑ j ∈ P with j < k ∧ M j = i, p j) =
      ∑ j ∈ P with j < k ∧ M j ∈ R, p j := by
  simp only [sum_filter, sum_comm (s := R) (t := P)]
  apply sum_congr rfl
  intro j hj
  by_cases he : j < k <;> simp [he, eq_comm]
private theorem water_filling_two_pool_crude_prefix_pool_mean_start {n m : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (M : Fin n → Fin m) (P : Finset (Fin n)) (R : Finset (Fin m))
    (k : Fin n) (s : ℝ)
    (hmin : ∀ i ∈ R, s ≤ ∑ j ∈ P with j < k ∧ M j = i, p j) :
    (R.card:ℝ)*s ≤ ∑ j ∈ P with j < k, p j := by
  have hs := sum_le_sum (f := fun _ => s) (s := R) hmin
  rw [water_filling_two_pool_crude_prefix_pool_strip p hp M P R k] at hs
  simpa using hs.trans (sum_le_sum_of_subset_of_nonneg
      (show P.filter (fun j => j < k ∧ M j ∈ R) ⊆ P.filter (fun j => j < k) by
        intro j hj; exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩)
         (fun j _ _ => hp j))

theorem water_filling_two_pool_crude_prefix {n m : ℕ} (hm : 0 < m)
    (p s : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (M : Fin n → Fin m)
    (S P : Finset (Fin n)) (R : Finset (Fin m)) (hPS : P ⊆ S)
    (hr : (m:ℝ) ≤ 3*R.card) (hh : (m:ℝ) ≤ 3*Rᶜ.card)
    (hRmin : ∀ k ∈ P, ∀ i ∈ R, s k ≤ ∑ j ∈ P with j < k ∧ M j=i,p j)
    (hHmin : ∀ k ∈ S \ P, ∀ i ∈ Rᶜ, s k ≤ ∑ j ∈ S \ P with j < k ∧ M j=i,p j)
    (Q g : ℝ) (hQ : 0 ≤ Q) (hg : (∑ j ∈ S,p j)^2 ≤ (m:ℝ)*g) :
    2*Q+2*(∑ j ∈ S,p j*s j) ≤ 3*(Q+g) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have pool (X : Finset (Fin n)) (Y : Finset (Fin m)) (hc : (m:ℝ) ≤ 3*Y.card)
      (hmin : ∀ j ∈ X, ∀ i ∈ Y, s j ≤ ∑ k ∈ X with k < j ∧ M k=i,p k) :
      2*(∑ j ∈ X,p j*s j)*(m:ℝ) ≤ 3*(∑ j ∈ X,p j)^2 := by
    have hpos : (0:ℝ)<Y.card := by linarith
    have hwait := parallel_pool_average_wait_bound X p s hp _ hpos
      (fun j hj => water_filling_two_pool_crude_prefix_pool_mean_start p hp M X Y j _ (hmin j hj))
    have hs : (∑ j ∈ X, p j)^2/(Y.card:ℝ)*(m:ℝ) ≤ 3*(∑ j ∈ X,p j)^2 := by
      have h0 := mul_le_mul_of_nonneg_left hc (div_nonneg (sq_nonneg (∑ j ∈ X,p j)) hpos.le)
      have he : (∑ j ∈ X,p j)^2/(Y.card:ℝ)*Y.card = (∑ j ∈ X,p j)^2 := div_mul_cancel₀ _ hpos.ne'
      linarith only [h0,he]
    exact (mul_le_mul_of_nonneg_right hwait hm'.le).trans hs
  have h₁ := pool P R hr hRmin
  have h₂ := pool (S \ P) Rᶜ hh hHmin
  have hsp := sum_sdiff hPS (f := p)
  have hsw := sum_sdiff hPS (f := fun j => p j*s j)
  have hsplit : (∑ j ∈ P,p j)^2+(∑ j ∈ S \ P,p j)^2 ≤ (∑ j ∈ S,p j)^2 := by
    rw [← hsp]
    nlinarith [mul_nonneg (sum_nonneg (s := P) (fun j _ => hp j)) (sum_nonneg (s := S \ P) (fun j _ => hp j))]
  apply le_of_mul_le_mul_right _ hm'
  nlinarith only [hg,hsplit,h₁,h₂,mul_nonneg hQ hm'.le,congrArg (fun y : ℝ => (m:ℝ)*y) hsw]
