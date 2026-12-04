import AFTD.Prelude

/-!
# hitting_splice_dense_root_potential

Topic: graphs   Node: 8f638b9a2122

Provenance: helper lemma. Positive dense-core pendant-arm splice toward OP-2435, arXiv:2611.34295.

In the dense-core range m₀≥a+b+1, the core potential contribution at zero is exactly ab(2m₀−1).
-/

open Finset

private def hsQ (M : ℚ) (s i : ℕ) : ℚ :=
  ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))

private lemma hsQsum (M : ℚ) (s n : ℕ) :
    (∑ i ∈ Finset.range n, hsQ M s i) =
      (M-2*(s : ℚ))*(n : ℚ)*((n : ℚ)+1)/2 +
        (n : ℚ)*((n : ℚ)+1)*(2*(n : ℚ)+1)/6 := by
  unfold hsQ
  induction n with
  | zero => norm_num
  | succ n ih => rw [Finset.sum_range_succ,ih]; push_cast; ring

theorem hitting_splice_dense_root_potential (a b m0 : ℕ) (hm : a+b+1 ≤ m0) :
    let t := a+b
    let M : ℚ := (m0+t : ℕ)
    let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
    M*(a : ℚ)*(b : ℚ) + (∑ i ∈ Finset.range t, |0-Q t i|) -
      (∑ i ∈ Finset.range a, |0-Q a i|) - (∑ i ∈ Finset.range b, |0-Q b i|) =
      (a : ℚ)*(b : ℚ)*(2*(m0 : ℚ)-1) := by
  dsimp only
  let t := a+b
  let M : ℚ := (m0+t : ℕ)
  change M*(a : ℚ)*(b : ℚ) + (∑ i ∈ Finset.range t, |0-hsQ M t i|) -
      (∑ i ∈ Finset.range a, |0-hsQ M a i|) - (∑ i ∈ Finset.range b, |0-hsQ M b i|) = _
  have habs (s : ℕ) (hs : s ≤ t) :
      (∑ i ∈ Finset.range s, |0-hsQ M s i|) = ∑ i ∈ Finset.range s, hsQ M s i := by
    have hnm : 2*s ≤ m0+t := by dsimp [t] at *; omega
    have hmq : 2*(s : ℚ) ≤ M := by dsimp [M]; exact_mod_cast hnm
    apply Finset.sum_congr rfl
    intro i hi
    have hq : 0 ≤ hsQ M s i := by
      unfold hsQ
      have hbase : 0 ≤ M-2*(s : ℚ) := sub_nonneg.mpr hmq
      positivity
    rw [zero_sub,abs_neg,abs_of_nonneg hq]
  rw [habs t le_rfl, habs a (by dsimp [t]; omega), habs b (by dsimp [t]; omega)]
  rw [hsQsum,hsQsum,hsQsum]
  dsimp [M,t]
  push_cast
  ring
