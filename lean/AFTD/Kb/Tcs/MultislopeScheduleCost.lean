import AFTD.Prelude

/-!
# multislope_schedule_cost

Topic: online_algorithms   Node: a0ea6a413a00

Provenance: formalization of a published result. Source: Tylor Meng, arXiv:2612.13287, Definition 2.1, Remark 2.2 and §7, Randomized algorithms. https://arxiv.org/pdf/2612.13287#page=5

For natural n, real sequences b,l,t on the naturals and real T, sum b(j) over 1≤j≤n with 0≤t(j)≤T. Add l(n)T and, for each i=0,…,n−1, add (l(i)−l(i+1)) times the minimum of the set containing T and every t(j) with i<j≤n and t(j)≥0. A negative time omits that option. t(0) is ignored.
-/

noncomputable def multislope_schedule_cost (n : ℕ) (b l t : ℕ → ℝ) (T : ℝ) : ℝ :=
    (∑ j ∈ Finset.Icc 1 n, if 0 ≤ t j ∧ t j ≤ T then b j else 0) + l n * T +
    ∑ i ∈ Finset.range n, (l i - l (i+1)) *
      ((insert T (((Finset.Icc (i+1) n).filter (fun j => 0 ≤ t j)).image t)).min'
        (Finset.insert_nonempty _ _))
