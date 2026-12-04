import AFTD.Prelude

/-!
# hitting_splice_dense_cross_bound

Topic: graphs   Node: e4248b72f322

Provenance: helper lemma. Dense-core pendant-arm splice estimate toward OP-2435, arXiv:2611.34295.

For two arms of lengths a and b and core size parameter m₀≥a+b+1, the sum of absolute cross-arm potential differences is at most the two corresponding potential sums minus ab(a+1)(b+1).
-/

open Finset

private def hscQ (M : ℚ) (s i : ℕ) : ℚ :=
  ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
private lemma hsc_sum_height (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i+1 : ℕ) : ℚ)) = (n : ℚ)*((n : ℚ)+1)/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring
private lemma hsc_cross_point (a b m0 i j : ℕ)
    (hi : i < a) (hj : j < b) (hm : a+b+1 ≤ m0) :
    let M : ℚ := (m0+(a+b) : ℕ)
    |hscQ M a i-hscQ M b j| ≤
      hscQ M a i+hscQ M b j-4*((i+1 : ℕ) : ℚ)*((j+1 : ℕ) : ℚ) := by
  dsimp only
  let M : ℚ := (m0+(a+b) : ℕ)
  have hfa : 0 ≤ M-2*(a : ℚ)+((i+1 : ℕ) : ℚ)-2*((j+1 : ℕ) : ℚ) := by
    dsimp [M]
    have hn : 2*a+2*(j+1) ≤ m0+(a+b)+(i+1) := by omega
    have hq : ((2*a+2*(j+1) : ℕ) : ℚ) ≤ ((m0+(a+b)+(i+1) : ℕ) : ℚ) := by exact_mod_cast hn
    push_cast at hq ⊢
    linarith
  have hfb : 0 ≤ M-2*(b : ℚ)+((j+1 : ℕ) : ℚ)-2*((i+1 : ℕ) : ℚ) := by
    dsimp [M]
    have hn : 2*b+2*(i+1) ≤ m0+(a+b)+(j+1) := by omega
    have hq : ((2*b+2*(i+1) : ℕ) : ℚ) ≤ ((m0+(a+b)+(j+1) : ℕ) : ℚ) := by exact_mod_cast hn
    push_cast at hq ⊢
    linarith
  have ha : 2*((i+1 : ℕ) : ℚ)*((j+1 : ℕ) : ℚ) ≤ hscQ M a i := by
    have h := mul_nonneg (show 0 ≤ ((i+1 : ℕ) : ℚ) by positivity) hfa
    dsimp [hscQ]
    nlinarith
  have hb : 2*((i+1 : ℕ) : ℚ)*((j+1 : ℕ) : ℚ) ≤ hscQ M b j := by
    have h := mul_nonneg (show 0 ≤ ((j+1 : ℕ) : ℚ) by positivity) hfb
    dsimp [hscQ]
    nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩
private lemma hsc_cross_sum (a b m0 : ℕ) (hm : a+b+1 ≤ m0) :
    let M : ℚ := (m0+(a+b) : ℕ)
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, |hscQ M a i-hscQ M b j|) ≤
      (b : ℚ)*(∑ i ∈ Finset.range a, hscQ M a i) +
      (a : ℚ)*(∑ j ∈ Finset.range b, hscQ M b j) -
      (a : ℚ)*(b : ℚ)*((a : ℚ)+1)*((b : ℚ)+1) := by
  dsimp only
  let M : ℚ := (m0+(a+b) : ℕ)
  change (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, |hscQ M a i-hscQ M b j|) ≤ _
  calc
    _ ≤ ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
        (hscQ M a i+hscQ M b j-4*((i+1 : ℕ) : ℚ)*((j+1 : ℕ) : ℚ)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hsc_cross_point a b m0 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hm
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hsc_sum_height]
      ring

theorem hitting_splice_dense_cross_bound (a b m0 : ℕ) (hm : a+b+1 ≤ m0) :
    let M : ℚ := (m0+(a+b) : ℕ)
    let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, |Q a i-Q b j|) ≤
      (b : ℚ)*(∑ i ∈ Finset.range a, Q a i) +
      (a : ℚ)*(∑ j ∈ Finset.range b, Q b j) -
      (a : ℚ)*(b : ℚ)*((a : ℚ)+1)*((b : ℚ)+1) := by
  simpa only [hscQ] using hsc_cross_sum a b m0 hm
