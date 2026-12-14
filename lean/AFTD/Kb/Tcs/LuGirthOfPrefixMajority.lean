import AFTD.Prelude
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuGirthTerminalOverlapIff
import AFTD.Kb.Tcs.LuPooledSurvivorSeed
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph

/-!
# lu_girth_of_prefix_majority

Topic: graphs   Node: 5eba1fa6680d

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

Over a finite field with 2 nonzero and for n≥5, suppose that at every prefix length 1≤r≤n−4 with positive lower count the top count strictly exceeds the lower count. Both dimensions 2n−4 and 2n−5 then have girth 2n.
-/

open LUGap in
theorem lu_girth_of_prefix_majority {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    {n : ℕ} (hn : 5 ≤ n)
    (hm : ∀ r : ℕ, 1 ≤ r → r ≤ n-4 → 0 < prefixPool F n r false →
      prefixPool F n r false < prefixPool F n r true) :
    (lazebnik_ustimenko_lambda_graph F (2*n-4)).girth=2*n ∧
    (lazebnik_ustimenko_lambda_graph F (2*n-5)).girth=2*n := by
  have hpos : ∀ j, j ≤ n - 4 → 0 < lu_pooled_survivor_count F n j := by
    intro j
    induction j with
    | zero =>
      intro _
      apply lu_pooled_survivor_seed h2
      omega
    | succ j ih =>
      intro hj
      have hj_pos : 0 < lu_pooled_survivor_count F n j := ih (by omega)
      have hj_bal : j + 1 < n := by omega
      have hbal := lu_pooled_prefix_balance h2 hj_bal
      have h1 : prefixPool F n (j + 1) true = lu_pooled_survivor_count F n (j + 1) := hbal.1
      have h2' : prefixPool F n (j + 1) true + prefixPool F n (j + 1) false = lu_pooled_survivor_count F n j := hbal.2
      by_contra hc
      have hT0 : prefixPool F n (j + 1) true = 0 := by omega
      have hLpos : 0 < prefixPool F n (j + 1) false := by omega
      have hr1 : 1 ≤ j + 1 := by omega
      have hr2 : j + 1 ≤ n - 4 := by omega
      have hcomp := hm (j + 1) hr1 hr2 hLpos
      omega
  have hterm_bal : (n - 5) + 1 < n := by omega
  have hbal := lu_pooled_prefix_balance h2 hterm_bal
  have heq : (n - 5) + 1 = n - 4 := by omega
  rw [heq] at hbal
  have hT := hbal.1
  have hSum := hbal.2
  have hpos4 : 0 < lu_pooled_survivor_count F n (n - 4) := hpos (n - 4) (by omega)
  have h_overlap : lu_pooled_survivor_count F n (n - 5) < 2 * lu_pooled_survivor_count F n (n - 4) := by
    by_cases hL0 : prefixPool F n (n - 4) false = 0
    · omega
    · have hLpos : 0 < prefixPool F n (n - 4) false := by omega
      have hr1 : 1 ≤ n - 4 := by omega
      have hr2 : n - 4 ≤ n - 4 := by omega
      have hcomp := hm (n - 4) hr1 hr2 hLpos
      omega
  have hmain := lu_girth_terminal_overlap_iff h2 n hn
  exact ⟨hmain.1.mpr h_overlap, hmain.2 h_overlap⟩
