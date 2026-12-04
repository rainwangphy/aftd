import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSpliceDenseCrossBound
import AFTD.Kb.Tcs.HittingSpliceDenseDispersion

/-!
# hitting_splice_dense_branch_bound

Topic: graphs   Node: dc8e431f07f1

Provenance: helper lemma. Dense-core pendant-arm splice estimate toward OP-2435, arXiv:2611.34295.

Suppose a, b, m are natural numbers with a+b+1 ≤ m. Write t=a+b, M=m+t, and Q_s(i)=(i+1)(M−2s+i+1). If D_s is the sum over 0≤i<j<s of |Q_s(j)−Q_s(i)| and X is the sum over i<a, j<b of |Q_a(i)−Q_b(j)|, then −ab(2m−1) ≤ −Mab+D_t−D_a−D_b−X.
-/

open Finset

private def hsmQ (M : ℚ) (s i : ℕ) : ℚ :=
  ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ))
private lemma hsm_q_sum (M : ℚ) (s n : ℕ) :
    (∑ i ∈ Finset.range n, hsmQ M s i) =
      (M-2*(s : ℚ))*(n : ℚ)*((n : ℚ)+1)/2 +
        (n : ℚ)*((n : ℚ)+1)*(2*(n : ℚ)+1)/6 := by
  unfold hsmQ
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem hitting_splice_dense_branch_bound (a b m0 : ℕ) (hm : a+b+1 ≤ m0) :
    let t := a+b;
    let M : ℚ := (m0+t : ℕ);
    let Q := fun s i : ℕ => ((i+1 : ℕ) : ℚ)*(M-2*(s : ℚ)+((i+1 : ℕ) : ℚ));
    let D := fun s : ℕ => ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j,
      |Q s j-Q s i|;
    let X := (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
      |Q a i-Q b j|);
    -((a : ℚ)*(b : ℚ)*(2*(m0 : ℚ)-1)) ≤
      -M*(a : ℚ)*(b : ℚ)+D t-D a-D b-X := by
  dsimp only
  let t := a+b
  let M : ℚ := (m0+t : ℕ)
  let D : ℕ → ℚ := fun s => ∑ j ∈ Finset.range s, ∑ i ∈ Finset.range j,
    |hsmQ M s j-hsmQ M s i|
  let X : ℚ := ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
    |hsmQ M a i-hsmQ M b j|
  change -((a : ℚ)*(b : ℚ)*(2*(m0 : ℚ)-1)) ≤
    -M*(a : ℚ)*(b : ℚ)+D t-D a-D b-X
  have hMa : 2*(a : ℚ) ≤ M := by
    dsimp [M,t]
    have h : 2*a ≤ m0+(a+b) := by omega
    exact_mod_cast h
  have hMb : 2*(b : ℚ) ≤ M := by
    dsimp [M,t]
    have h : 2*b ≤ m0+(a+b) := by omega
    exact_mod_cast h
  have hMt : 2*(t : ℚ) ≤ M := by
    dsimp [M,t]
    have h : 2*(a+b) ≤ m0+(a+b) := by omega
    exact_mod_cast h
  have hDa : D a = (a : ℚ)*((a : ℚ)-1)*((a : ℚ)+1)*(M-(a : ℚ)+1)/6 :=
    by simpa only [D, hsmQ] using hitting_splice_dense_dispersion M a hMa
  have hDb : D b = (b : ℚ)*((b : ℚ)-1)*((b : ℚ)+1)*(M-(b : ℚ)+1)/6 :=
    by simpa only [D, hsmQ] using hitting_splice_dense_dispersion M b hMb
  have hDt : D t = (t : ℚ)*((t : ℚ)-1)*((t : ℚ)+1)*(M-(t : ℚ)+1)/6 :=
    by simpa only [D, hsmQ] using hitting_splice_dense_dispersion M t hMt
  have hcross : X ≤ (b : ℚ)*(∑ i ∈ Finset.range a, hsmQ M a i) +
      (a : ℚ)*(∑ j ∈ Finset.range b, hsmQ M b j) -
      (a : ℚ)*(b : ℚ)*((a : ℚ)+1)*((b : ℚ)+1) :=
    by simpa only [X, M, t, hsmQ] using hitting_splice_dense_cross_bound a b m0 hm
  have hpoly : -M*(a : ℚ)*(b : ℚ)+D t-D a-D b -
      ((b : ℚ)*(∑ i ∈ Finset.range a, hsmQ M a i) +
        (a : ℚ)*(∑ j ∈ Finset.range b, hsmQ M b j) -
        (a : ℚ)*(b : ℚ)*((a : ℚ)+1)*((b : ℚ)+1)) =
      -((a : ℚ)*(b : ℚ)*(2*(m0 : ℚ)-1)) := by
    rw [hDt,hDa,hDb,hsm_q_sum,hsm_q_sum]
    dsimp [M,t]
    push_cast
    ring
  linarith
