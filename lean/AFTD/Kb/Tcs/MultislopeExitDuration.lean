import AFTD.Prelude

/-!
# multislope_exit_duration

Topic: online_algorithms   Node: 32b33ab9b709

Provenance: original. Related work: Tylor Meng, arXiv:2612.13287, §7, Randomized algorithms, and Theorem 5.4. https://arxiv.org/pdf/2612.13287#page=25 The logarithmic flow formulation is proposed here.

For natural m,i, a real sequence d, a real R and a real array f indexed by pairs of naturals, return the sum over i<j≤m of d(j) times the real logarithm of (R minus the sum of f(i,k) for j<k≤m) divided by (R minus the sum of f(i,k) for j≤k≤m), with the entire quotient inside the logarithm. Use Lean's real division and log for all inputs.
-/

noncomputable def multislope_exit_duration (m i : ℕ) (d : ℕ → ℝ)
    (R : ℝ) (f : ℕ → ℕ → ℝ) : ℝ := ∑ j ∈ Finset.Ioc i m, d j * Real.log
    ((R - ∑ k ∈ Finset.Ioc j m, f i k) / (R - ∑ k ∈ Finset.Icc j m, f i k))
