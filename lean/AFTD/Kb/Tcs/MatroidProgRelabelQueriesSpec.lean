import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidProgRelabelQueries
import AFTD.Kb.Tcs.MatroidColoopDetectionLogLog

/-!
# matroid_prog_relabel_queries_spec

Topic: algorithms   Node: 273c1fd8ece2

Provenance: helper lemma. Correctness of composing abstract presence-test programs with the raw query oracle.

Translating every query of a program through q gives the same output and query cost as running the original program against the composed oracle.
-/

theorem matroid_prog_relabel_queries_spec
    {α β γ : Type} (q : Finset α → Finset β)
    (o : Finset β → Bool) (p : ColoopLogLog.Prog α γ) :
    (matroid_prog_relabel_queries q p).val o = p.val (fun Q => o (q Q)) ∧
    (matroid_prog_relabel_queries q p).cost o = p.cost (fun Q => o (q Q)) := by
  induction p with
  | ret x =>
    simp [matroid_prog_relabel_queries, ColoopLogLog.Prog.val, ColoopLogLog.Prog.cost]
  | ask Q cont ih =>
    simp [matroid_prog_relabel_queries, ColoopLogLog.Prog.val, ColoopLogLog.Prog.cost]
    exact ih (o (q Q))
