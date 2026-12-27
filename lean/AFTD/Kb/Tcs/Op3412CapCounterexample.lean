import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412CapScore
import AFTD.Kb.Tcs.DigraphIsTournament

/-!
# op3412_cap_counterexample

Topic: combinatorics   Node: efcf46161ce3

Provenance: original. Related work: OP-3412 campaign experiment 81627. A proposed substitute for the synchronization hypothesis of op3412_scheduled_path_bound using local ranks on two trees of paths.

It is false that for all natural numbers n,k with 1 ≤ k < n, all Boolean adjacency functions e on Fin n whose digraph is a tournament, and all Bool colourings c of Fin n, four times the second component of op3412_cap_score e c k is at most the sum of the first components of op3412_cap_score at e and its transpose with the same c and k.
-/

private def op3412_cap_arcs (i j : Fin 15) : Bool :=
  let masks : List ℕ := [32766, 32764, 32760, 29296, 29280, 30144, 30080, 31000,
    30744, 30176, 31128, 29304, 24576, 16384, 0]
  (masks.getD i.val 0).testBit j.val

set_option maxHeartbeats 2400000
set_option maxRecDepth 8000

theorem op3412_cap_counterexample :
    ¬ ∀ (n k : ℕ) (e : Fin n → Fin n → Bool) (c : Fin n → Bool),
      1 ≤ k → k < n → digraph_is_tournament (Digraph.mk' e) →
      4 * (op3412_cap_score e c k).2 ≤
        (op3412_cap_score e c k).1 + (op3412_cap_score (fun i j => e j i) c k).1 := by
  intro h
  have ht : digraph_is_tournament (Digraph.mk' op3412_cap_arcs) := by
    unfold digraph_is_tournament
    decide +kernel
  have hf : op3412_cap_score op3412_cap_arcs (fun i => Nat.testBit 504 i.val) 4 =
      (272, 144) := by decide +kernel
  have hr : op3412_cap_score (fun i j : Fin 15 => op3412_cap_arcs j i)
      (fun i => Nat.testBit 504 i.val) 4 = (267, 144) := by decide +kernel
  specialize h 15 4 op3412_cap_arcs (fun i => Nat.testBit 504 i.val) (by decide) (by decide) ht
  rw [hf, hr] at h
  exact (by decide : ¬ (4 * 144 ≤ 272 + 267)) h
