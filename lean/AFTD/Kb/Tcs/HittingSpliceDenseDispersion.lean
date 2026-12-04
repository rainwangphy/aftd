import AFTD.Prelude

/-!
# hitting_splice_dense_dispersion

Topic: graphs   Node: dc980081d39c

Provenance: helper lemma. Dense-core pendant-arm splice estimate toward OP-2435, arXiv:2611.34295.

For M≥2s, the pairwise absolute dispersion of Q(i)=(i+1)(M−2s+i+1) for 0≤i<s equals s(s−1)(s+1)(M−s+1)/6.
-/

open Finset

private def hsdQ (M : ℚ) (s i : ℕ) : ℚ :=
  ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
private lemma hsd_q_sum (M : ℚ) (s n : ℕ) :
    (∑ i ∈ Finset.range n, hsdQ M s i) =
      (M-2*(s : ℚ))*(n : ℚ)*((n : ℚ)+1)/2 +
        (n : ℚ)*((n : ℚ)+1)*(2*(n : ℚ)+1)/6 := by
  unfold hsdQ
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring
private lemma hsd_dispersion (M : ℚ) (s n : ℕ) :
    (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, (hsdQ M s j-hsdQ M s i)) =
      (n : ℚ)*((n : ℚ)-1)*((n : ℚ)+1)*(M-2*(s : ℚ)+(n : ℚ)+1)/6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      hsd_q_sum]
    unfold hsdQ
    push_cast
    ring
private lemma hsd_q_mono (M : ℚ) (s : ℕ) (hM : 2*(s : ℚ) ≤ M) :
    Monotone (hsdQ M s) := by
  intro i j hij
  have hijq : (i : ℚ) ≤ (j : ℚ) := by exact_mod_cast hij
  have h1 : 0 ≤ (j : ℚ)-(i : ℚ) := sub_nonneg.mpr hijq
  have hbase : 0 ≤ M-2*(s : ℚ) := sub_nonneg.mpr hM
  have h2 : 0 ≤ M-2*(s : ℚ)+((i+1 : ℕ) : ℚ)+((j+1 : ℕ) : ℚ) := by positivity
  have hp := mul_nonneg h1 h2
  unfold hsdQ
  push_cast at *
  nlinarith
private lemma hsd_abs_dispersion (M : ℚ) (s : ℕ) (hM : 2*(s : ℚ) ≤ M) :
    (∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j, |hsdQ M s j-hsdQ M s i|) =
      (s : ℚ)*((s : ℚ)-1)*((s : ℚ)+1)*(M-(s : ℚ)+1)/6 := by
  have hmono := hsd_q_mono M s hM
  calc
    _ = ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j, (hsdQ M s j-hsdQ M s i) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_of_nonneg (sub_nonneg.mpr (hmono (le_of_lt (Finset.mem_range.mp hi))))]
    _ = _ := by
      rw [hsd_dispersion]
      ring

theorem hitting_splice_dense_dispersion (M : ℚ) (s : ℕ) (hM : 2*(s : ℚ) ≤ M) :
    let Q := fun i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
    (∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j, |Q j-Q i|) =
      (s : ℚ)*((s : ℚ)-1)*((s : ℚ)+1)*(M-(s : ℚ)+1)/6 := by
  simpa only [hsdQ] using hsd_abs_dispersion M s hM
