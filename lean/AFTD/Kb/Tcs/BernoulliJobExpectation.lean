import AFTD.Prelude

/-!
# bernoulli_job_expectation

Topic: approximation   Node: 5a9ecbe7200a

Provenance: formalization of a published result. Source: von Aspern, Schulz and Vairo, arXiv:2611.30731 (2026), Theorem 3 and equations (8)–(9). https://arxiv.org/html/2611.30731v1 The Bernoulli formulas specialize the expectation to independent two-point processing times.

For a scalar function f of n job lengths and a vector b, sum over all subsets S of jobs the value of f at the vector equal to b on S and zero elsewhere, times q raised to |S| times (1−q) raised to n−|S|. For q in [0,1] this is expectation for independent jobs which have length b_j with common probability q and length zero otherwise.
-/

noncomputable def bernoulli_job_expectation {n : ℕ} (q : ℝ) (b : Fin n → ℝ)
    (f : (Fin n → ℝ) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), (q ^ S.card * (1-q) ^ (n-S.card)) *
    f (fun j => if j ∈ S then b j else 0)
