import AFTD.Prelude
import AFTD.Kb.Tcs.FigureEightGraph
import AFTD.Kb.Tcs.IsThrackleable

/-!
# thrackle_conjecture_implies_figure_eight_twelve_twelve_not_thrackleable

Topic: graphs   Node: a6e67bfbfec3

Provenance: original. Related work: arXiv:2612.39642 Sec. 5, Question 1

Assuming Conway's thrackle conjecture that every thrackleable simple graph on Fin n has at most n edges, and that the figure-eight graph figure_eight_graph 12 12 has 24 edges, figure_eight_graph 12 12 is not thrackleable.
-/

/-- Conway's thrackle conjecture implies that the figure-eight graph on two 12-cycles is not thrackleable. -/
theorem thrackle_conjecture_implies_figure_eight_twelve_twelve_not_thrackleable
    (hConway : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsThrackleable G → G.edgeSet.ncard ≤ n)
    (hCard : (figure_eight_graph 12 12).edgeSet.ncard = 24) :
    ¬ IsThrackleable (figure_eight_graph 12 12) := by
  intro hT
  have hle := hConway 23 (figure_eight_graph 12 12) hT
  rw [hCard] at hle
  omega
