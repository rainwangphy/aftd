import AFTD.Prelude

/-!
# hitting_splice_dense_tail_sum_comparison

Topic: graphs   Node: 57fd697b1028

Provenance: helper lemma. Finite-sum comparison used for the edge-rich pendant-arm splice toward OP-2435, arXiv:2611.34295.

Let a,b,x,y,u be natural numbers with x ≤ a and y ≤ b. Put M=2(a+b)+1+u and let T(s,k) be the sum for i from 0 through k−1 of (s−i)(M−s−i), evaluated in the rationals. Then T(a,x)+T(b,y) ≤ T(a+b,x+y).
-/

private lemma aftd_hs_dense_tail_nonnegative (a b x y u : ℚ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hxa : x ≤ a) (hyb : y ≤ b) :
    0 ≤ u*(a*b-(a-x)*(b-y)) + x*(b-y)*(b-y+1) + y*(a-x)*(a-x+1) := by
  have hax : 0 ≤ a-x := sub_nonneg.mpr hxa
  have hby : 0 ≤ b-y := sub_nonneg.mpr hyb
  have ha : 0 ≤ a := le_trans hx hxa
  have hab : 0 ≤ a*b-(a-x)*(b-y) := by
    have h₁ := mul_nonneg hx hby
    have h₂ := mul_nonneg ha hy
    nlinarith
  positivity

open Finset

private def aftdHsTailSum (s k : ℕ) (M : ℚ) : ℚ :=
  ∑ i ∈ Finset.range k, ((s : ℚ) - (i : ℚ)) * (M - (s : ℚ) - (i : ℚ))

private def aftdHsTailFormula (s k M : ℚ) : ℚ :=
  k*s*(M-s) - M*k*(k-1)/2 + k*(k-1)*(2*k-1)/6

private lemma aftd_hs_tail_formula (s k : ℕ) (M : ℚ) :
    aftdHsTailSum s k M = aftdHsTailFormula s k M := by
  induction k with
  | zero => simp [aftdHsTailSum, aftdHsTailFormula]
  | succ k ih =>
    unfold aftdHsTailSum at *
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.cast_succ]
    unfold aftdHsTailFormula
    ring

private lemma aftd_hs_dense_tail_formula_identity (a b x y u : ℚ) :
    let M := 2*(a+b)+1+u
    aftdHsTailFormula (a+b) (x+y) M - aftdHsTailFormula a x M - aftdHsTailFormula b y M =
    u*(a*b-(a-x)*(b-y)) + x*(b-y)*(b-y+1) + y*(a-x)*(a-x+1) := by
  dsimp [aftdHsTailFormula]
  ring

private lemma aftd_hs_dense_tail_compare (a b x y u : ℕ) (hxa : x ≤ a) (hyb : y ≤ b) :
    let M : ℚ := 2*((a : ℚ)+(b : ℚ))+1+(u : ℚ)
    aftdHsTailSum a x M + aftdHsTailSum b y M ≤ aftdHsTailSum (a+b) (x+y) M := by
  dsimp only
  rw [aftd_hs_tail_formula, aftd_hs_tail_formula, aftd_hs_tail_formula]
  push_cast
  have hx : (x : ℚ) ≤ a := by exact_mod_cast hxa
  have hy : (y : ℚ) ≤ b := by exact_mod_cast hyb
  have hn := aftd_hs_dense_tail_nonnegative (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ) (u : ℚ)
    (by positivity) (by positivity) (by positivity) hx hy
  have hi := aftd_hs_dense_tail_formula_identity (a : ℚ) (b : ℚ) (x : ℚ) (y : ℚ) (u : ℚ)
  dsimp only at hi
  linarith

theorem hitting_splice_dense_tail_sum_comparison
    (a b x y u : ℕ) (hxa : x ≤ a) (hyb : y ≤ b) :
    let M : ℚ := 2*((a : ℚ)+(b : ℚ))+1+(u : ℚ)
    (∑ i ∈ Finset.range x, ((a : ℚ)-(i : ℚ))*(M-(a : ℚ)-(i : ℚ))) +
    (∑ i ∈ Finset.range y, ((b : ℚ)-(i : ℚ))*(M-(b : ℚ)-(i : ℚ))) ≤
    (∑ i ∈ Finset.range (x+y), (((a+b : ℕ) : ℚ)-(i : ℚ))*(M-((a+b : ℕ) : ℚ)-(i : ℚ))) := by
  simpa only [aftdHsTailSum] using aftd_hs_dense_tail_compare a b x y u hxa hyb
