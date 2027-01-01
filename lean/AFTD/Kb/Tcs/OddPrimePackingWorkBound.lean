import AFTD.Prelude
import AFTD.Kb.Tcs.RowLogPotentialLoss
import AFTD.Kb.Tcs.OddPrimeRowEntropyGap

/-!
# odd_prime_packing_work_bound

Topic: graphs   Node: cab1f5d1c92b

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Obstruction in the idealized row model for a fixed list of relative prime spacings.

On finite types let x be a positive probability vector with maximum at i and entropy at most log 2 + 1/400, using natural logarithms. Each row p has a nonnegative real mass m(p) and a nonnegative probability vector y(p) with maximum at j(p). A function f from rows to pairs of rows and column indices is injective on C. For every p in C, writing f(p)=(q,s), require m(p) ≤ m(q)y(q,s). On every row p of mass at least ten, assume x(i)y(p,j(p)) ≤ 0.501, x(r)y(p,j(p)) ≤ 0.251 for r different from i, and x(r)y(p,s) ≤ 0.126 for r different from i and s different from j(p). Then the sum of m(p)(−log x(i)+1/64) over rows of mass at least ten is at most the sum of m(p)log(max(m(p),1)) over rows outside C.
-/

open Classical in
theorem odd_prime_packing_work_bound {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
    (x : ι → ℝ) (i : ι) (m : ρ → ℝ) (y : ρ → κ → ℝ) (j : ρ → κ)
    (C : Finset ρ) (f : ρ → ρ × κ)
    (hx : ∀ r, 0 < x r) (sx : ∑ r, x r = 1) (mx : ∀ r, x r ≤ x i)
    (budget : -(∑ r, x r * Real.log (x r)) ≤ Real.log 2 + 1/400)
    (hm : ∀ p, 0 ≤ m p)
    (hy : ∀ p s, 0 ≤ y p s) (sy : ∀ p, ∑ s, y p s = 1)
    (my : ∀ p s, y p s ≤ y p (j p))
    (inj : Set.InjOn f ↑C)
    (cover : ∀ p ∈ C, m p ≤ m (f p).1 * y (f p).1 (f p).2)
    (first : ∀ p, 10 ≤ m p → x i * y p (j p) ≤ 0.501)
    (two : ∀ p, 10 ≤ m p → ∀ r, r ≠ i → x r * y p (j p) ≤ 0.251)
    (four : ∀ p, 10 ≤ m p → ∀ r, r ≠ i → ∀ s, s ≠ j p → x r * y p s ≤ 0.126) :
    (∑ p, if 10 ≤ m p then m p * (-Real.log (x i) + 1/64) else 0) ≤
      ∑ p ∈ Finset.univ \ C, m p * Real.log (max (m p) 1) := by
  classical
  let cost (t : ℝ) := t * Real.log (max t 1)
  let v (a : ρ × κ) := m a.1 * y a.1 a.2
  have nonneg (a : ρ × κ) : 0 ≤ v a := mul_nonneg (hm _) (hy _ _)
  have pos (t : ℝ) : 0 ≤ Real.log (max t 1) := Real.log_nonneg (le_max_right _ _)
  have pay : (∑ p ∈ C, cost (m p)) ≤ ∑ p, ∑ s, cost (m p*y p s) := by
    calc
      _ ≤ ∑ p ∈ C, cost (v (f p)) := by
        apply Finset.sum_le_sum
        intro p hp
        have h : m p ≤ v (f p) := cover p hp
        exact mul_le_mul h (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
          (max_le_max h le_rfl)) (pos _) (nonneg _)
      _ = ∑ a ∈ C.image f, cost (v a) := by rw [Finset.sum_image inj]
      _ ≤ ∑ a : ρ × κ, cost (v a) := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun a _ _ => mul_nonneg (nonneg a) (pos _))
      _ = _ := by rw [Fintype.sum_prod_type]
  have loss (p : ρ) :
      (if 10 ≤ m p then m p * (-Real.log (x i) + 1/64) else 0) +
      (∑ s, cost (m p*y p s)) ≤ cost (m p) := by
    have hone (s : κ) : y p s ≤ 1 := by
      rw [← sy p]
      exact Finset.single_le_sum (f:=y p) (fun s _ => hy p s) (Finset.mem_univ s)
    refine le_trans (add_le_add ?_ le_rfl) (row_log_potential_loss (hm p) _ (hy p) (sy p) hone)
    by_cases h : 10 ≤ m p
    · rw [if_pos h, if_pos h]
      have he := odd_prime_row_entropy_gap x (y p) i (j p) hx (hy p) sx (sy p) mx (my p)
        budget (first p h) (two p h) (four p h)
      exact mul_le_mul_of_nonneg_left he.le (hm p)
    simp [h]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => loss p)
  rw [Finset.sum_add_distrib] at total
  have split := Finset.sum_sdiff (Finset.subset_univ C) (f:=fun p => cost (m p))
  change _ ≤ ∑ p ∈ Finset.univ \ C, cost (m p)
  linarith only [total,pay,split]
