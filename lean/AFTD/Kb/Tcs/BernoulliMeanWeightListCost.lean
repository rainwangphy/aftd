import AFTD.Prelude
import AFTD.Kb.Tcs.BernoulliJobExpectation
import AFTD.Kb.Tcs.ParallelListNextStart

/-!
# bernoulli_mean_weight_list_cost

Topic: approximation   Node: ebd73211afa4

Provenance: formalization of a published result. Source: von Aspern, Schulz and Vairo, arXiv:2611.30731 (2026), Theorem 3 and equations (8)–(9). https://arxiv.org/html/2611.30731v1 The Bernoulli formulas specialize the expectation to independent two-point processing times.

For two-point independent job lengths, equal to b_j with probability q and zero otherwise, assign job j weight q b_j. In the given index order schedule each job on a least loaded machine. Its expected weighted completion cost is bernoulli_job_expectation applied to the sum of the products of q b_j with realized length plus the start time from parallel_list_next_start on all preceding lengths. The formula also specifies the cost at general real q by the same finite sum.
-/

noncomputable def bernoulli_mean_weight_list_cost (m n : ℕ) (q : ℝ) (b : Fin n → ℝ) : ℝ :=
  bernoulli_job_expectation q b (fun p =>
    ∑ j : Fin n, (q * b j) * (p j + parallel_list_next_start m ((List.ofFn p).take j.val)))
