import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain

/-!
# cut_rooted_bridge_prefix_structure

Topic: graphs   Node: cac1207acd4c

Provenance: helper lemma. Rooted chain bookkeeping toward OP-2743, arXiv:2612.00029.

An end gadget followed by l bridges is connected, has l nonroot cut vertices, and has a+l vertices.
-/

open CycleCut1491 CycleCut1491.Word

theorem cut_rooted_bridge_prefix_structure (a l : ℕ) (ha : 2 ≤ a) :
    let R := TerminalCore1491.along (first a ha) l
    valid R ∧ away R = l ∧ Fintype.card R.V = a+l := by
  let R := TerminalCore1491.along (first a ha) l
  have hv := folds_valid (first a ha) (start_valid a ha).1 (List.replicate l bridge)
  have hs := fold_size (first a ha) (List.replicate l bridge)
  refine ⟨hv.1, ?_, ?_⟩
  · simpa [R, TerminalCore1491.along, (start_valid a ha).2] using hv.2
  · simpa [R, TerminalCore1491.along] using hs
