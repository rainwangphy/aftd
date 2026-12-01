import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidColoopDetectionLogLog

/-!
# matroid_prog_relabel_queries

Topic: algorithms   Node: 2801be643e8f

Provenance: helper lemma. Query translation for composing hidden-class presence tests with the raw independence oracle.

Translate every set queried by a finite-output query program through a specified map, preserving its branching structure and returned value.
-/

def matroid_prog_relabel_queries {α β γ : Type} (q : Finset α → Finset β) :
    ColoopLogLog.Prog α γ → ColoopLogLog.Prog β γ
  | .ret x => .ret x
  | .ask Q cont => .ask (q Q) (fun b => matroid_prog_relabel_queries q (cont b))
