import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeExitDuration

/-!
# multislope_level_flow

Topic: online_algorithms   Node: 951ae1d994b6

Provenance: original. Related work: Tylor Meng, arXiv:2612.13287, §7, Randomized algorithms, and Theorem 5.4. https://arxiv.org/pdf/2612.13287#page=25 The logarithmic flow formulation is proposed here.

For a natural m, a real sequence d and a real R, there exist real arrays f,g on pairs of naturals and a real sequence C, with C(0)=0, C(i)≥0 through m and f(i,j),g(i,j) nonnegative on i<j≤m. For every i<m the sum of f(i,j)+g(i,j) over i<j≤m equals 1 at i=0 and otherwise equals the sum of f(k,i)+g(k,i) over k<i. For each i<m let P be the sum of d(j)g(i,j) over i<j≤m and H be multislope_exit_duration m i d R f. Require P≤C(i), H≤d(i+1)−d(i), and C(i+1)≤C(i)−P+R(d(i+1)−d(i)−H). No conditions on unused entries or further hypotheses on m,d,R.
-/

def multislope_level_flow (m : ℕ) (d : ℕ → ℝ) (R : ℝ) : Prop := ∃ (f g : ℕ → ℕ → ℝ) (C : ℕ → ℝ),
    C 0 = 0 ∧ (∀ i, i ≤ m → 0 ≤ C i) ∧
    (∀ i j, i < j → j ≤ m → 0 ≤ f i j ∧ 0 ≤ g i j) ∧
    ∀ i, i < m →
      (∑ j ∈ Finset.Ioc i m, (f i j + g i j)) =
        (if i = 0 then 1 else ∑ k ∈ Finset.range i, (f k i + g k i)) ∧
      (∑ j ∈ Finset.Ioc i m, d j * g i j) ≤ C i ∧
      multislope_exit_duration m i d R f ≤ d (i+1) - d i ∧
      C (i+1) ≤ C i - (∑ j ∈ Finset.Ioc i m, d j * g i j) +
        R * (d (i+1) - d i - multislope_exit_duration m i d R f)
