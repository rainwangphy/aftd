import AFTD.Prelude
import AFTD.Kb.Physics.CradleBinaryParityBlock
import AFTD.Kb.Physics.CradleBinaryParityInductive
import AFTD.Kb.Physics.CradleBinaryLyapunovStep

/-!
# cradle_binary_parity_rounding

Topic: classical_mechanics   Node: f9fed33476f0

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Fix M=10⁷. Induct on block count t for 2(tM) steps, maintaining terminal parity sums c,d with c²+d²≤(10⁵ M)² and all prefix sums ≤10¹³. Use cradle_binary_parity_block on x shifted by 2tM, starting at the last value. Finset.sum_range_add splits each parity sum. Each block increment has magnitude ≤2M, so the dot product guarantees nonincrease of the square if |c|+|d|≥10000M. Otherwise use the triangle inequality. For intermediate prefixes add at most 2M. Take t=N+1 and restrict.

Given a real sequence with all increments between 1/100 and 99/100, any integer z within two of the initial value, and a natural N, there is an integer sequence starting at z with increments zero or one through the first 2N steps and pointwise error at most two there. For every i≤N the absolute error sum on the first i odd labels and on the first i positive even labels is at most 10¹³.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 3600

theorem cradle_binary_parity_rounding {x : ℕ → ℝ} {z : ℤ} (N : ℕ)
    (z0 : |(z:ℝ)-x 0| ≤ 2)
    (diff : ∀ i, 1/100 ≤ x (i+1)-x i ∧ x (i+1)-x i ≤ 99/100) :
    ∃ v : ℕ → ℤ, v 0=z ∧ (∀ i, i < 2*N → v i ≤ v (i+1) ∧ v (i+1) ≤ v i+1) ∧
      (∀ i, i ≤ 2*N → |(v i:ℝ)-x i| ≤ 2) ∧
      ∀ i, i ≤ N → ∀ s : ℕ, 1 ≤ s → s ≤ 2 →
        |∑ j ∈ Finset.range i, ((v (2*j+s):ℝ)-x (2*j+s))| ≤ 10^13 := by
  obtain ⟨v,h0,gap,err,_,bounds⟩ := cradle_binary_parity_inductive x z z0 diff N
  refine ⟨v,h0,fun i hi => gap i (by omega),fun i hi => err i (by omega),?_⟩
  exact fun i hi => bounds i (by omega)
