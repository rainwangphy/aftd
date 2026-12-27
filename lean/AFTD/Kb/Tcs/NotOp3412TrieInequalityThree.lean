import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412BranchData
import AFTD.Kb.Tcs.DigraphIsTournament

/-!
# not_op3412_trie_inequality_three

Topic: combinatorics   Node: 0de338457882

Provenance: original. Related work: OP-3412 campaign experiment 81533. A proposed substitute for the synchronization hypothesis of op3412_scheduled_path_bound using local ranks on two trees of paths.

It is false that for every natural number n, Boolean adjacency function e on Fin n whose digraph is a tournament, and Bool colouring c of Fin n, the sum of the first list from op3412_branch_data e c 3, the sum of the first list from op3412_branch_data with the reversed adjacency e and the same c and length 3, and twice the second component from op3412_branch_data e c 3 together are at most the natural number n minus 3 times the length of the first list from op3412_branch_data e c 3 (subtract 3 before multiplying).
-/

private def op3412_nine_arcs (i j : Fin 9) : Bool :=
  let masks : List ℕ := [78,76,184,176,291,259,188,307,79]
  (masks.getD i.val 0).testBit j.val

set_option maxHeartbeats 2000000

theorem not_op3412_trie_inequality_three :
    ¬ ∀ (n : ℕ) (e : Fin n → Fin n → Bool) (c : Fin n → Bool),
      digraph_is_tournament (Digraph.mk' e) →
      (op3412_branch_data e c 3).1.sum + (op3412_branch_data (fun i j => e j i) c 3).1.sum +
        2 * (op3412_branch_data e c 3).2 ≤ (n - 3) * (op3412_branch_data e c 3).1.length := by
  intro h
  have ht : digraph_is_tournament (Digraph.mk' op3412_nine_arcs) := by
    unfold digraph_is_tournament
    decide +kernel
  let c : Fin 9 → Bool := fun i => decide (i.val < 6)
  have hf : (op3412_branch_data op3412_nine_arcs c 3).1.sum = 45 ∧
      (op3412_branch_data op3412_nine_arcs c 3).2 = 12 ∧
      (op3412_branch_data op3412_nine_arcs c 3).1.length = 18 := by
    unfold c
    decide +kernel
  have hr : (op3412_branch_data (fun i j : Fin 9 => op3412_nine_arcs j i) c 3).1.sum = 45 := by
    unfold c
    decide +kernel
  have hle := h 9 op3412_nine_arcs c ht
  rw [hf.1, hr, hf.2.1, hf.2.2] at hle
  exact (by decide : ¬ ((45 : ℕ) + 45 + 2 * 12 ≤ (9 - 3) * 18)) hle
