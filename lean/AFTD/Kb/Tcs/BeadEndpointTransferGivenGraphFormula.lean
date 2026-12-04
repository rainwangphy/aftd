import AFTD.Prelude
import AFTD.Kb.Tcs.CutChainOneAntipodalBead
import AFTD.Kb.Tcs.CutChainGraph
import AFTD.Kb.Tcs.CutChainOneBeadTwoEqChain
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.BeadCountExpression
import AFTD.Kb.Tcs.BeadEndpointNaturalFormulaBound

/-!
# bead_endpoint_transfer_given_graph_formula

Topic: graphs   Node: 4c5a84514663

Provenance: helper lemma. Conditional endpoint-transfer implication toward arXiv:2612.00029, Conjecture 1.

If the exact one-bead graph count formula holds for all natural parameters, transferring a nontrivial internal bead to the smaller endpoint strictly lowers the connected-subset count.
-/

theorem bead_endpoint_transfer_given_graph_formula
    (formula : ∀ n c a b k p : ℕ,
      2≤c → 2≤a → 2≤b → 2≤k → p+1<c → a+b+c+k=n+4 →
      (connected_vertex_subset_count (cut_chain_one_antipodal_bead n c a b k p) : ℤ) =
        bead_count_expression (a*(a-1)/2 : ℕ) (b*(b-1)/2 : ℕ)
          (k*(k-1)/2 : ℕ) p (c-2-p : ℕ) (1+(k-1)*(k-1)/4 : ℕ) k
          (if a=3 then 1 else 0) (if b=3 then 1 else 0))
    (n c a b k p : ℕ)
    (hc : 2 ≤ c) (ha : 2 ≤ a) (hb : 2 ≤ b) (hk : 3 ≤ k)
    (hp : p+1 < c) (hn : a+b+c+k = n+4)
    (hside : a*(a-1)/2+p ≤ b*(b-1)/2+(c-2-p)) :
    connected_vertex_subset_count (cut_chain_graph n c (a+k-2) b) <
      connected_vertex_subset_count (cut_chain_one_antipodal_bead n c a b k p) := by
  have hbefore := formula n c a b k p hc ha hb (by omega) hp hn
  have hnew : (a+k-2)+b+c+2=n+4 := by omega
  have hafter := formula n c (a+k-2) b 2 p hc (by omega) hb (by omega) hp hnew
  rw [cut_chain_one_bead_two_eq_chain n c (a+k-2) b p hp] at hafter
  norm_num only at hafter
  have hcmp := bead_endpoint_natural_formula_bound a b k p (c-2-p) ha hk hside
  rw [←hafter, ←hbefore] at hcmp
  exact_mod_cast hcmp
