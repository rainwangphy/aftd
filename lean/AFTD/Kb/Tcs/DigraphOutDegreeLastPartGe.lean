import AFTD.Prelude

/-!
# digraph_out_degree_last_part_ge

Topic: graphs   Node: c85aaf938c22

Provenance: helper lemma. arXiv:2612.24977 (proof of Lemma 3)

Let d_out be a natural number, let r be a natural number, and let d be a sequence of positive natural numbers indexed by Fin (r + 1) (satisfying ∀ i, 0 < d i) such that 1 + ∑ i, (d i - 1) ≤ d_out. If deg_in : Fin r → ℕ and deg_in_last : ℕ are natural numbers such that deg_in i ≤ d (i.castSucc) - 1 for all i : Fin r and d_out ≤ (∑ i, deg_in i) + deg_in_last, then d (Fin.last r) ≤ deg_in_last.
-/

/-- Degree lower bound for the remaining part when other parts take at most d_i - 1 out-neighbors each. -/
lemma digraph_out_degree_last_part_ge
    (d_out : ℕ) {r : ℕ} (d : Fin (r + 1) → ℕ) (hd : ∀ i, 0 < d i)
    (h_out : 1 + ∑ i, (d i - 1) ≤ d_out)
    (deg_in : Fin r → ℕ) (deg_in_last : ℕ)
    (h_deg : ∀ i : Fin r, deg_in i ≤ d (i.castSucc) - 1)
    (h_sum : d_out ≤ (∑ i : Fin r, deg_in i) + deg_in_last) :
    d (Fin.last r) ≤ deg_in_last := by
  have h1 : ∑ i : Fin (r + 1), (d i - 1) = (∑ i : Fin r, (d (i.castSucc) - 1)) + (d (Fin.last r) - 1) :=
    Fin.sum_univ_castSucc (fun i => d i - 1)
  have h2 : ∑ i : Fin r, deg_in i ≤ ∑ i : Fin r, (d (i.castSucc) - 1) :=
    Finset.sum_le_sum (fun i _ => h_deg i)
  have h3 : 0 < d (Fin.last r) := hd (Fin.last r)
  omega
