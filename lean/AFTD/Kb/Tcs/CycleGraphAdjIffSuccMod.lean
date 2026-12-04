import AFTD.Prelude
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation

/-!
# cycle_graph_adj_iff_succ_mod

Topic: graphs   Node: 9c3d4985833c

Provenance: helper lemma. Cycle edge indexing for the one-bead decomposition toward arXiv:2612.00029, Conjecture 1.

Two vertices of a finite cycle of order at least two are adjacent exactly when either is the cyclic successor of the other.
-/

theorem cycle_graph_adj_iff_succ_mod (n : ℕ) (hn : 2 ≤ n) (u v : Fin n) :
    (SimpleGraph.cycleGraph n).Adj u v ↔
      (u.val+1)%n=v.val ∨ (v.val+1)%n=u.val := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ m =>
      rw [SimpleGraph.cycleGraph_adj]
      simp [sub_eq_iff_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt, Nat.add_comm, eq_comm, or_comm]
