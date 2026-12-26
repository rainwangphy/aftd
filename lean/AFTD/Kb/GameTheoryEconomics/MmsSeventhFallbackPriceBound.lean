import AFTD.Prelude

/-!
# mms_seventh_fallback_price_bound

Topic: fair_division   Node: 7d3b1a46af2e

Provenance: helper lemma. OP-4106, IN-2833. Scalar comparison suggested by experiments 80601 and 80628. First-player fallback in the shadow auction for subadditive_one_seventh_mms. See state/campaigns/subadditive_one_seventh_mms/fallback.md and arXiv:2612.31277 §3.

For positive real d,p and nonnegative q, suppose n=d≤15 or (n,d)=(9,8). Put f(x)=x/(1+7x/8), h=n/(1+dq), l=n/(dp). Then either h f(p)<1 or both h f(q)<1 and 2l f(q)<1. This is a numerical sufficient condition in the proposed two-stage bid method.
-/

set_option maxHeartbeats 800000

theorem mms_seventh_fallback_price_bound (n d p q : ℝ)
    (positive : 0 < d) (types : (n = d ∧ n ≤ 15) ∨ (n = 9 ∧ d = 8))
    (hp : 0 < p) (hq : 0 ≤ q) :
    n*p < (1+d*q)*(1+7/8*p) ∨
      (n*q < (1+d*q)*(1+7/8*q) ∧ 2*n*q < d*p*(1+7/8*q)) := by
  have g : 0 < n := by rcases types with h|h <;> linarith
  have a : n*q < (1+d*q)*(1+7/8*q) := by
    rcases types with h|h
    · rw [h.1]
      nlinarith [mul_nonneg positive.le (sq_nonneg q)]
    rw [h.1,h.2]
    nlinarith [sq_nonneg (112*q-1)]
  have key : 2*n^2*q < (1+d*q)*(d+(d+2*n)*(7/8)*q) := by
    rcases types with h|h
    · rw [h.1]
      have hd : d ≤ 15 := by linarith
      have s : 2*q < (1/15+q)*(1+21/8*q) := by
        nlinarith [sq_nonneg (630*q-99)]
      have z : 2*d*q < (1+d*q)*(1+21/8*q) := by
        nlinarith only [mul_lt_mul_of_pos_left s positive,
          mul_nonneg (show 0 ≤ 15-d by linarith) (show 0 ≤ 1+21/8*q by positivity)]
      nlinarith only [mul_lt_mul_of_pos_left z positive]
    rw [h.1,h.2]
    nlinarith [sq_nonneg (1456*q-301)]
  by_cases b : n*p < (1+d*q)*(1+7/8*p)
  · exact .inl b
  refine .inr ⟨a,?_⟩
  by_contra! c
  push Not at b
  have x : 0 < n-(1+d*q)*(7/8) := by
    apply pos_of_mul_pos_left _ hp.le
    nlinarith
  have i := mul_le_mul_of_nonneg_left c x.le
  have j := mul_le_mul_of_nonneg_right b (show 0 ≤ d*(1+7/8*q) by positivity)
  nlinarith only [i,j,key]
