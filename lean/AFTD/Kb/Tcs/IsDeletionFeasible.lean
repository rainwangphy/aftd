import AFTD.Prelude

/-!
# is_deletion_feasible

Topic: information   Node: ab19f93d2101

Provenance: formalization of a published result. Source: scout/2612-50645-intersection-sizes-of-binary-deletion-balls-settling-a-conj.md:213

An integer $M \ge 1$ is called $(q, t)$-deletion-feasible if there exist an integer $n \ge t$ and sequences $u, v \in (\mathrm{Fin}\,q)^n$ at deletion distance at least $t$ such that the number of common subsequences of length $n - t$ is $M$.
-/

/-- An integer M ≥ 1 is (q, t)-deletion-feasible if there exist length-n words u, v over Fin q with deletion distance at least t sharing M common t-deletion reads. -/
def is_deletion_feasible (q t M : ℕ) : Prop := 1 ≤ M ∧ ∃ n : ℕ, t ≤ n ∧ ∃ (u v : List (Fin q)),
  u.length = n ∧ v.length = n ∧
  (∀ w : List (Fin q), w.Sublist u → w.Sublist v → w.length + t ≤ n) ∧
  ((u.sublistsLen (n - t)).toFinset ∩ (v.sublistsLen (n - t)).toFinset).card = M
