import AFTD.Prelude

/-!
# condorcet_regular_fold_interval

Topic: social_choice   Node: 120635ab288b

Provenance: helper lemma. OP-4157, IN-2587. A necessary condition on the regular tree for the four-seat fold certificate condorcet_four_local_gap. The problem comes from https://hexagonmath.org/pdf/2611.00898v1. The mixed block test motivated the estimate.

Let H take values in [0,1] on the natural numbers, and suppose the fold envelope holds at u on every index j in [a,b) with coefficients q(j) within 1/N of p. Here p is nonnegative, u belongs to [0,1], and 4 p u cubed equals one. If the interval contains N positive-width steps of length w, then some j in it has squared distance between H(j) and u at most 4/N.
-/

set_option maxHeartbeats 2200000

theorem condorcet_regular_fold_interval(H q : ℕ → ℝ) (N a b w : ℕ) (hN : 0 < N)
    (lo : ∀ j, 0 ≤ H j) (hi : ∀ j, H j ≤ 1)
    (p u : ℝ) (hp : 0 ≤ p) (hu : 0 ≤ u) (hu' : u ≤ 1) (crit : 4*p*u^3 = 1)
    (length : a+N*w ≤ b)
    (near : ∀ j, a ≤ j → j < b → |q j - p| ≤ 1/(N:ℝ))
    (cut : ∀ j, a ≤ j → j < b →
      u - q j*u^4 ≤ H (j+w) - q j*(H j)^4 + 1/(N:ℝ))
    (hw : 0 < w) :
    ∃ j, a ≤ j ∧ j < b ∧ (H j - u)^2 ≤ 4/(N:ℝ) := by
  have nn : (0:ℝ)<N := by exact_mod_cast hN
  have sparse : ∃ i < N, H (a+(i+1)*w) - H (a+i*w) ≤ 1/(N:ℝ) := by
    by_contra! h
    have hstep (i : ℕ) (hi : i < N) : (i+1:ℕ)/(N:ℝ) < H (a+(i+1)*w) := by
      induction i with
      | zero =>
        have hh := h 0 hi
        push_cast
        linarith [lo (a+0*w)]
      | succ i ih =>
        have hh := ih (by omega)
        push_cast at hh ⊢
        rw [add_div]
        linarith [h (i+1) hi]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have e := hstep k (by omega)
    rw [show k+1=N by omega,div_self nn.ne'] at e
    exact (not_le.mpr e) (hi _)
  obtain ⟨i,ii,is⟩ := sparse
  let j := a+i*w
  have aj : a ≤ j := Nat.le_add_right _ _
  have jb : j < b := (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right ii hw) _).trans_le length
  refine ⟨j,aj,jb,?_⟩
  rw [Nat.add_mul,one_mul,← Nat.add_assoc] at is
  change H (j+w) - H j ≤ _ at is
  have err : (q j-p)*(u^4-(H j)^4) ≤ 1/(N:ℝ) := by
    have d : |u^4-(H j)^4| ≤ 1 := by
      rw [abs_le]
      have hu4 := pow_le_one₀ hu hu' (n:=4)
      have hh4 := pow_le_one₀ (lo j) (hi j) (n:=4)
      constructor <;> linarith [pow_nonneg hu 4,pow_nonneg (lo j) 4]
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) d).trans (near j aj jb)
  have upper : u-p*u^4 - (H j-p*(H j)^4) ≤ 3/(N:ℝ) := by
    have e : 3/(N:ℝ) = 1/(N:ℝ) + 1/(N:ℝ) + 1/(N:ℝ) := by ring
    rw [e]
    linarith only [cut j aj jb,err,is]
  have bound : 3/4 ≤ p*((H j)^2+2*u*H j+3*u^2) := by
    have v := lo j
    nlinarith [mul_nonneg (mul_nonneg hp (sq_nonneg u)) (sub_nonneg.mpr hu'),
      mul_nonneg hp (sq_nonneg (H j)),mul_nonneg (mul_nonneg hp hu) v]
  have eq : u-p*u^4 - (H j-p*(H j)^4) =
      p*((H j)^2+2*u*H j+3*u^2)*(H j-u)^2 := by
    linear_combination (H j-u)*crit
  rw [eq] at upper
  have mul := (mul_le_mul_of_nonneg_right bound (sq_nonneg (H j-u))).trans upper
  have e : 4/(N:ℝ) = 4/3 * (3/(N:ℝ)) := by ring
  rw [e]
  linarith only [mul]
