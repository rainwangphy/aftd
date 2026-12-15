import AFTD.Prelude

/-!
# multislope_offline_cost

Topic: online_algorithms   Node: 8eb530d2802d

Provenance: formalization of a published result. Source: Tylor Meng, arXiv:2612.13287, Definition 2.1, Remark 2.2 and §7, Randomized algorithms. https://arxiv.org/pdf/2612.13287#page=5

For natural n, real sequences b,l indexed by naturals and real T, return the minimum of b(i)+l(i)T over i=0,…,n.
-/

noncomputable def multislope_offline_cost (n : ℕ) (b l : ℕ → ℝ) (T : ℝ) : ℝ := (Finset.range (n+1)).inf' (by simp) (fun i => b i + l i * T)
