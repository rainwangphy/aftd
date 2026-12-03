import AFTD.Prelude
import AFTD.Kb.Tcs.CutEndGadget

/-!
# cut_end_gadget_sanity

Topic: graphs   Node: 2ae89fc60c52

Provenance: helper lemma. Endpoint gadget counts for the one-bead decomposition toward arXiv:2612.00029, Conjecture 1.

The three-vertex gadget is a fork and the four-vertex gadget is a cycle.
-/

theorem cut_end_gadget_sanity :
  cut_end_gadget 3 (by decide) = SimpleGraph.starGraph (0 : Fin 3) ∧
    cut_end_gadget 4 (by decide) = SimpleGraph.cycleGraph 4 := by
  simp [cut_end_gadget]
