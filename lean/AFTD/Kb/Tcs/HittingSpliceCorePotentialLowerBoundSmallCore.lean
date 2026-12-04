import AFTD.Prelude

/-!
# hitting_splice_core_potential_lower_bound_small_core

Topic: graphs   Node: c628f84fa312

Provenance: helper lemma. Arithmetic step toward the pendant-arm splice for OP-2435, arXiv:2611.34295, Section 3.

For integers 1 ≤ a ≤ b, m0 ≤ b, and a nonnegative rational z, put t=a+b, M=m0+t and Q_s(i)=(i+1)(M−2s+i+1). Define C(x)=Mab+∑_{0≤i<t}|x−Q_t(i)|−∑_{0≤i<a}|x−Q_a(i)|−∑_{0≤i<b}|x−Q_b(i)|. Then C(0) ≤ C(z).
-/

private lemma hitting_splice_core_potential_lower_bound_small_core_phi
    {z : ℚ} (hz : 0 ≤ z) {p q : ℚ} (h : p ≤ q) :
    |z - q| - |q| ≤ |z - p| - |p| := by
  have key : ∀ r : ℚ, |z - r| - |r| = z - 2 * min z (max r 0) := by
    intro r
    rcases le_or_gt r 0 with hr | hr
    · rw [max_eq_right hr, min_eq_right hz]
      rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ z - r), abs_of_nonpos hr]
      ring
    · rw [max_eq_left hr.le]
      rcases le_or_gt r z with hrz | hrz
      · rw [min_eq_right hrz]
        rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ z - r), abs_of_nonneg hr.le]
        ring
      · rw [min_eq_left hrz.le]
        rw [abs_of_neg (by linarith : z - r < 0), abs_of_nonneg hr.le]
        ring
  rw [key p, key q]
  have hle : max p 0 ≤ max q 0 := max_le_max_right 0 h
  have := min_le_min_left z hle
  linarith

theorem hitting_splice_core_potential_lower_bound_small_core
    (a b m0 : ℕ) (z : ℚ) (ha : 1 ≤ a) (hab : a ≤ b) (hm : m0 ≤ b)
    (hz : 0 ≤ z) :
    let t := a+b
    let M : ℚ := (m0+t : ℕ)
    let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ) * (M - 2*(s : ℚ) + ((i+1 : ℕ) : ℚ))
    let C := fun x : ℚ => M*(a : ℚ)*(b : ℚ)
      + ∑ i ∈ Finset.range t, |x-Q t i|
      - ∑ i ∈ Finset.range a, |x-Q a i|
      - ∑ i ∈ Finset.range b, |x-Q b i|
    C 0 ≤ C z := by
  dsimp only
  simp only [zero_sub, abs_neg]
  let Q : ℕ → ℕ → ℚ := fun s i => ((i+1 : ℕ) : ℚ) * ((↑(m0 + (a+b)) : ℚ) - 2*(s : ℚ) + ((i+1 : ℕ) : ℚ))
  show ((↑(m0 + (a+b)) : ℚ) * ↑a * ↑b
        + ∑ i ∈ Finset.range (a+b), |Q (a+b) i|
        - ∑ i ∈ Finset.range a, |Q a i|
        - ∑ i ∈ Finset.range b, |Q b i|)
      ≤ ((↑(m0 + (a+b)) : ℚ) * ↑a * ↑b
        + ∑ i ∈ Finset.range (a+b), |z - Q (a+b) i|
        - ∑ i ∈ Finset.range a, |z - Q a i|
        - ∑ i ∈ Finset.range b, |z - Q b i|)
  have hQta : ∀ i : ℕ, Q (a+b) i ≤ Q a i := by
    intro i
    simp only [Q]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hb : (0:ℚ) ≤ (b:ℚ) := by positivity
    push_cast
    linarith
  have hQtb : ∀ j : ℕ, Q (a+b) (a+j) ≤ Q b j := by
    intro j
    simp only [Q]
    have ha' : (0:ℚ) ≤ (a:ℚ) := by positivity
    have hm' : (↑m0 : ℚ) ≤ ↑b := by exact_mod_cast hm
    push_cast
    nlinarith [ha', hm']
  have hcore : (∑ i ∈ Finset.range (a+b), (|z - Q (a+b) i| - |Q (a+b) i|))
      ≥ (∑ i ∈ Finset.range a, (|z - Q a i| - |Q a i|))
        + (∑ i ∈ Finset.range b, (|z - Q b i| - |Q b i|)) := by
    rw [Finset.sum_range_add]
    apply add_le_add
    · apply Finset.sum_le_sum
      intro i hi
      exact hitting_splice_core_potential_lower_bound_small_core_phi hz (hQta i)
    · apply Finset.sum_le_sum
      intro j hj
      exact hitting_splice_core_potential_lower_bound_small_core_phi hz (hQtb j)
  have eT : (∑ i ∈ Finset.range (a+b), |z - Q (a+b) i|) - (∑ i ∈ Finset.range (a+b), |Q (a+b) i|)
      = ∑ i ∈ Finset.range (a+b), (|z - Q (a+b) i| - |Q (a+b) i|) :=
    (Finset.sum_sub_distrib (fun i => |z - Q (a+b) i|) (fun i => |Q (a+b) i|)).symm
  have eA : (∑ i ∈ Finset.range a, |z - Q a i|) - (∑ i ∈ Finset.range a, |Q a i|)
      = ∑ i ∈ Finset.range a, (|z - Q a i| - |Q a i|) :=
    (Finset.sum_sub_distrib (fun i => |z - Q a i|) (fun i => |Q a i|)).symm
  have eB : (∑ i ∈ Finset.range b, |z - Q b i|) - (∑ i ∈ Finset.range b, |Q b i|)
      = ∑ i ∈ Finset.range b, (|z - Q b i| - |Q b i|) :=
    (Finset.sum_sub_distrib (fun i => |z - Q b i|) (fun i => |Q b i|)).symm
  have h1 : (∑ i ∈ Finset.range (a+b), |z - Q (a+b) i|) - (∑ i ∈ Finset.range (a+b), |Q (a+b) i|)
      ≥ ((∑ i ∈ Finset.range a, |z - Q a i|) - (∑ i ∈ Finset.range a, |Q a i|))
        + ((∑ i ∈ Finset.range b, |z - Q b i|) - (∑ i ∈ Finset.range b, |Q b i|)) := by
    rw [eT, eA, eB]
    exact hcore
  linarith [h1]
