import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiPolynomialPrimitive

/-!
# bonsai_spine_integral_loss

Topic: combinatorics   Node: 6c16aeed9842

Provenance: helper lemma. OP-3598 via arXiv:2612.18870, Conjecture 6.9 and Corollary 7.7. Experiment 66948. This refutes injectivity of a single integrated auxiliary weight for the chain model. The two densities model an empty chain of sides with h leaves at the bottom and h unary ancestors with empty bottom respectively. Lower hooks of actual trees contain extra terms.

For each positive h the two polynomial densities y(1+(y−1)x)^h and y x^h times the sum of y^i over i from zero through h differ as functions of y and x, but their integrals with respect to x over [0,1] agree for every real y.
-/

theorem bonsai_spine_integral_loss (h : ℕ) (pos : 0 < h) :
    let p := fun y x : ℝ => y * (1+(y-1)*x)^h
    let q := fun y x : ℝ => y * x^h * ∑ i ∈ Finset.range (h+1), y^i
    p ≠ q ∧ ∀ y, (∫ x in (0:ℝ)..1, p y x) = ∫ x in (0:ℝ)..1, q y x := by
  dsimp only
  constructor
  · intro e
    have z := congrFun (congrFun e 1) 0
    simp [zero_pow pos.ne'] at z
  intro y
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul]
  by_cases e : y=1
  · subst y
    rw [integral_pow]
    simp
    exact (inv_mul_cancel₀ (by positivity)).symm
  have a := intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1) (fun x : ℝ => x^h) (y-1) 1
  rw [smul_eq_mul,mul_zero,add_zero,mul_one,show 1+(y-1) = y by ring,integral_pow,one_pow] at a
  apply mul_left_cancel₀ (sub_ne_zero.mpr e)
  rw [integral_pow,zero_pow (Nat.succ_ne_zero _),one_pow,sub_zero]
  have g := geom_sum_mul y (h+1)
  calc
    _ = y * ((y-1) * ∫ x in (0:ℝ)..1, (1+(y-1)*x)^h) := by ring
    _ = _ := by rw [a,←g]; ring
