import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# coloring_profile_large_cutoff

Topic: information   Node: 6332de566d60

Provenance: helper lemma. Step toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For t ≥ 2000000 and c ≥ 2, let z be positive with cz < 1 satisfying every integer-core inequality. There is a cutoff 2 ≤ k < t with 8kcz ≤ 1 and tcz < k(1−cz)^k (1−8kcz·cz)^(t−k).
-/

theorem coloring_profile_large_cutoff
    (t c : ℕ) (ht : 2000000 ≤ t) (hc : 2 ≤ c)
    (z : ℝ) (hz : 0 < z) (hcz : (c : ℝ)*z < 1)
    (h : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1 - ((c : ℝ)-x)*z)^t) :
    ∃ k : ℕ, 2 ≤ k ∧ k < t ∧ 8 * k * c * z ≤ 1 ∧
      (t : ℝ) * (c*z) < k * (1-c*z)^k * (1-8*k*c*z*c*z)^(t-k) := by
  let r : ℝ := c*z
  let a := (t : ℝ)*r
  have ht' : (2000000 : ℝ) ≤ t := by exact_mod_cast ht
  have hr : 0 < r := by unfold r; positivity
  have ha : 0 < a := by unfold a; positivity
  have hsmall : r/3 ≤ (1-r/2)^t := by
    have h₁ : (c : ℝ) ≤ 3 * ((c / 2 : ℕ) : ℝ) := by exact_mod_cast (show c ≤ 3*(c/2) by omega)
    have h₂ : 2 * ((c / 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast (show 2*(c/2) ≤ c by omega)
    refine le_trans ?_ ((h (c/2) (by omega)).trans ?_)
    · unfold r; nlinarith
    · apply pow_le_pow_left₀
      · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (c/2)) hz.le]
      · unfold r; nlinarith
  have hexp : a * Real.exp (a/2) ≤ 3 * t := by
    have he : (1-r/2)^t ≤ Real.exp (-(a/2)) := by
      have heq : -(a/2) = (t : ℝ)* (-(r/2)) := by unfold a; ring
      rw [heq,Real.exp_nat_mul]
      apply pow_le_pow_left₀ (by unfold r; linarith)
      linarith only [Real.add_one_le_exp (-(r/2))]
    rw [Real.exp_neg] at he
    rw [inv_eq_one_div] at he
    have hl := (le_div_iff₀ (Real.exp_pos (a/2))).mp (hsmall.trans he)
    change ((t : ℝ)*r) * Real.exp (a/2) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) t)]
  have hcube : 100 * (a+1)^3 < (t : ℝ) := by
    by_cases hlo : a ≤ 25
    · have h3 := pow_le_pow_left₀ (by linarith : 0 ≤ a+1) (by linarith : a+1 ≤ 26) 3
      linarith
    have he : 400 < Real.exp 6 := by num_ineq
    have hl : 20*a ≤ Real.exp (a/4) := by
      have hx := Real.add_one_le_exp (a/4-6)
      have hy := mul_le_mul (show (400 : ℝ) ≤ Real.exp 6 from he.le) hx
        (by linarith) (Real.exp_pos 6).le
      rw [← Real.exp_add, show 6+(a/4-6) = a/4 by ring] at hy
      linarith
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ 20*a) hl 2
    rw [sq (Real.exp _), ← Real.exp_add, show a/4+a/4 = a/2 by ring] at hs
    have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ a+1)
      (show a+1 ≤ 26/25*a by linarith) 3
    linarith only [h3, mul_le_mul_of_nonneg_left hs ha.le, hexp, pow_pos ha 3]
  let k := ⌈2*a⌉₊ + 1
  have hk : 2 ≤ k := by
    have : 0 < ⌈2*a⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega
  have hk' : 2*a < (k : ℝ) := by
    unfold k
    push_cast
    linarith [Nat.le_ceil (2*a)]
  have hk'' : (k : ℝ) ≤ 2*(a+1) := by
    unfold k
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*a by positivity)]
  have hkt : k < t := by
    have : (k : ℝ) < t := by
      nlinarith [sq_nonneg a, pow_pos ha 3]
    exact_mod_cast this
  have h1 : (k : ℝ)*r < 1/8 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (t : ℝ) by positivity)
    have hka : 8*(k : ℝ)*a < t := by
      nlinarith [mul_le_mul_of_nonneg_right hk'' ha.le, sq_nonneg a, pow_pos ha 3]
    unfold a at hka
    linarith
  have h2 : (t : ℝ) * (8*k*r*r) < 1/4 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (t : ℝ) by positivity)
    have hka : 32*(k : ℝ)*a^2 < t := by
      nlinarith [mul_le_mul_of_nonneg_right hk'' (sq_nonneg a), sq_nonneg a, pow_pos ha 3]
    unfold a at hka
    linarith
  have hs : 8*k*r*r < 1 := by
    have := mul_le_mul_of_nonneg_right ht' (show 0 ≤ 8*k*r*r by positivity)
    linarith
  have h3 : 7/8 ≤ (1-r)^k := by
    rw [sub_eq_add_neg]
    exact le_trans (by linarith) (one_add_mul_le_pow (by unfold r; linarith) k)
  have h4 : 3/4 ≤ (1-8*k*r*r)^(t-k) := by
    rw [sub_eq_add_neg]
    have htk : ((t-k : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t k
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) _)
    linarith only [h2, mul_le_mul_of_nonneg_right htk (show 0 ≤ 8*k*r*r by positivity)]
  refine ⟨k,hk,hkt,by unfold r at h1; linarith,?_⟩
  have heq : 8*(k : ℝ)*c*z*c*z = 8*(k : ℝ)*r*r := by unfold r; ring
  rw [heq,mul_assoc]
  change a < (k : ℝ)*((1-r)^k * _)
  have hx := mul_le_mul h3 h4 (by norm_num) (by linarith)
  linarith only [hk',mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) k),ha]
