import AFTD.Prelude
import AFTD.Kb.Tcs.PreorderHasPerfectMatching

/-!
# preorder_has_perfect_matching_decidable

Topic: combinatorics   Node: 4a81882ee50c

Provenance: original. Related work: folklore

For any natural number $n$, any preorder on $\mathrm{Fin}(n)$ with decidable relation $\le$, and any two finite subsets $S, T \subseteq \mathrm{Fin}(n)$, it is decidable whether there exists a perfect matching from $S$ to $T$ (a bijection $e : S \simeq T$ such that $s \le e(s)$ for all $s \in S$).
-/

/-- Decidability of the existence of a perfect matching in G_τ[S, T] when the preorder has decidable order. -/
instance preorder_has_perfect_matching_decidable {n : ℕ} [Preorder (Fin n)] [DecidableLE (Fin n)] (S T : Finset (Fin n)) : Decidable (preorder_has_perfect_matching S T) := by
  dsimp [preorder_has_perfect_matching]
  infer_instance
