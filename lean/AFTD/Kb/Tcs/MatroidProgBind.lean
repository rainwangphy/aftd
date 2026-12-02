import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidColoopDetectionLogLog

/-!
# matroid_prog_bind

Topic: algorithms   Node: 133f1c6437f4

Provenance: helper lemma. step towards matroid_hidden_anchored_low_bin_incidence_linear

For query programs p : Prog α β and a continuation k : β → Prog α γ, matroid_prog_bind p k is the program that first runs p and then runs the continuation k applied to p's output value. It performs exactly the queries of p followed by the queries of k on that output.
-/

/-- Sequencing for query programs: run `p`, then continue with `k` applied to its output. -/
def matroid_prog_bind {α β γ : Type} : ColoopLogLog.Prog α β → (β → ColoopLogLog.Prog α γ) → ColoopLogLog.Prog α γ
| .ret b, k => k b
| .ask S f, k => .ask S (fun b => matroid_prog_bind (f b) k)
