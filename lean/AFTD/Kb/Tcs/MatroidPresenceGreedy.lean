import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidColoopDetectionLogLog

/-!
# matroid_presence_greedy

Topic: algorithms   Node: b18ffa358468

Provenance: helper lemma. A composable greedy presence-test program for hidden-class coverage.

Scan the given rows and delete each row whenever a Boolean presence query says the remaining set is still sufficient; return the final set.
-/

def matroid_presence_greedy {α : Type} [DecidableEq α] :
    List α → Finset α → ColoopLogLog.Prog α (Finset α)
  | [], A => .ret A
  | x :: xs, A => .ask (A.erase x) (fun b =>
      matroid_presence_greedy xs (if b then A.erase x else A))
