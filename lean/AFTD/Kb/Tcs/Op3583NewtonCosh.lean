import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583DdMul
import AFTD.Kb.Tcs.Op3583NewtonNonneg
import AFTD.Kb.Tcs.Op3583Dd

/-!
# op3583_newton_cosh

Topic: combinatorics   Node: 31d2e270bcff

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

A linear combination nonnegative on the Newton basis is nonnegative on cosh(f) minus one if every divided difference of f is nonnegative, including its values.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem op3583_newton_cosh (x : ℕ → ℝ) (p : ℕ)
    (hx : ∀ i j, i < j → j ≤ p → x i < x j)
    (w f : ℕ → ℝ)
    (hw : ∀ k ≤ p, 0 ≤ ∑ j ∈ range (p+1), w j * ∏ l ∈ range k, (x j - x l))
    (hf : ∀ n i, i+n ≤ p → 0 ≤ op3583_dd x n i f) :
    0 ≤ ∑ j ∈ range (p+1), w j * (Real.cosh (f j) - 1) := by
  have hp (m : ℕ) (hm : 1 ≤ m) (n i : ℕ) (h : i+n ≤ p) :
      0 ≤ op3583_dd x n i (fun j => (f j)^m) := by
    induction m, hm using Nat.le_induction generalizing n i with
    | base => simpa only [pow_one] using hf n i h
    | succ m _ ih =>
      simp only [pow_succ]
      rw [op3583_dd_mul x p hx _ _ _ _ h]
      apply sum_nonneg
      intro k hk
      have := mem_range.mp hk
      exact mul_nonneg (ih k i (by omega)) (hf _ _ (by omega))
  let a := fun (n j : ℕ) => (f j)^(2*(n+1)) / (Nat.factorial (2*(n+1)) : ℝ)
  have lim (j : ℕ) :
      Tendsto (fun N => ∑ n ∈ range N, a n j) atTop (𝓝 (Real.cosh (f j) - 1)) := by
    have h := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh (f j))
    simpa [a] using h.tendsto_sum_nat
  have hl : Tendsto (fun N => ∑ j ∈ range (p+1), w j * (∑ n ∈ range N, a n j)) atTop
      (𝓝 (∑ j ∈ range (p+1), w j * (Real.cosh (f j) - 1))) :=
    tendsto_finsetSum _ fun j _ => (lim j).const_mul (w j)
  apply ge_of_tendsto' hl
  intro N
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro n _
  dsimp only [a]
  simp only [← mul_div_assoc,← sum_div]
  apply div_nonneg _ (by positivity)
  exact op3583_newton_nonneg x p hx w (fun j => (f j)^(2*(n+1))) hw
    (fun k hk => hp (2*(n+1)) (by omega) k 0 (by omega))
