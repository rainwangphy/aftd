import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuEdgeCycleUniformAsymptoticWide
import AFTD.Kb.Tcs.LuEdgeCycleUniformAsymptoticBalanced

/-!
# lu_edge_cycle_uniform_asymptotic

Topic: graphs   Node: 413b2f7d2a33

Provenance: original. Related work: Original asymptotic version of the edge counting question in Yang, Cai, Zhang and Sun, Counting Girth Cycles in the Graphs D(4,q), Problem 1, https://doi.org/10.3390/axioms15080626. Compare Zhang et al., https://arxiv.org/abs/2611.16470, and AFTD lu_girth_factor_criterion and lu_girth_linear_fields.

There exists an absolute positive natural number b such that for every finite field F in Type 0 with (2 : F) nonzero, writing q = Nat.card F, for all natural k,n with k at least 2, either k+4 = 2n or k+5 = 2n, and n at most q, and all adjacent vertices x,y of lazebnik_ustimenko_lambda_graph F k (vertex type LUWalk.V F k), the following holds. Put d = floor((n+1)/2) + 1 plus one more if k mod 4 = 3. The natural distance (absolute difference) between simple_graph_cycles_starting_with_edge of this graph with first step x to y at length 2n and q^d is at most b times n times q^(d−1). Count cycles of the specified length whether or not this is the girth. There is no coprimality assumption on n.
-/

theorem lu_edge_cycle_uniform_asymptotic :
    ∃ b : ℕ, 0 < b ∧ ∀ (F : Type) [Field F] [Finite F], (2 : F) ≠ 0 →
      ∀ k n : ℕ, 2 ≤ k → (k+4 = 2*n ∨ k+5 = 2*n) → n ≤ Nat.card F →
      ∀ x y : LUWalk.V F k, (lazebnik_ustimenko_lambda_graph F k).Adj x y →
        let d := (n+1)/2 + 1 + (if k % 4 = 3 then 1 else 0)
        Nat.dist (simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k)
          x y (2*n)) (Nat.card F ^ d) ≤ b*n*Nat.card F ^ (d-1) := by
  obtain ⟨a,ha,h⟩ := lu_edge_cycle_uniform_asymptotic_balanced
  obtain ⟨b,hb,g⟩ := lu_edge_cycle_uniform_asymptotic_wide
  refine ⟨a+b,by omega,?_⟩
  intro F _ _ h2 k n hk hkn hq x y adj
  by_cases he : k%4=3
  · let m := n/2
    have hn : n=2*m := by dsimp [m];omega
    have hd : (n+1)/2=m := by omega
    dsimp only
    rw [if_pos he,hd,show 2*n=4*m by omega,show m+1+1-1=m+1 by omega]
    exact (g F h2 k m hk (by omega) (by omega) x y adj).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (by omega) hn.ge))
  · dsimp only
    rw [if_neg he,add_zero,Nat.add_sub_cancel]
    exact (h F h2 k n hk hkn he hq x y adj).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right a b)))
