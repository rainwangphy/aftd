import AFTD.Prelude
import AFTD.Kb.Tcs.PosetPairBalance

/-!
# poset_balance_constant

Topic: combinatorics   Node: 82d096e3f838

Provenance: formalization of a published result. Source: arXiv:2612.29035 Section 1

The balance constant `δ(le)` of a binary relation `le` on `Fin n`, defined as the maximum of `poset_pair_balance le x y` over all distinct pairs `(x, y)` in `Fin n × Fin n` (and `0` if no such pairs exist).
-/

/-- The balance constant delta(P) = max_{x ≠ y} min(e(x < y), e(y < x)) / e(P). -/
noncomputable def poset_balance_constant {n : ℕ} (le : Fin n → Fin n → Prop) : ℚ := by
  classical
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  exact if h : pairs.Nonempty then
    pairs.sup' h (fun p => poset_pair_balance le p.1 p.2)
  else 0
