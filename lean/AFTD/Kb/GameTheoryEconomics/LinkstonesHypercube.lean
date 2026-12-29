import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinkstonesGame
import AFTD.Kb.Tcs.HypercubeGraph
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# linkstones_hypercube

Topic: combinatorial_games   Node: d9c0c347c123

Provenance: formalization of a published result. Source: arXiv:2612.31793 Sec. 5 -- A New Combinatorial Game, LinkStones: Definition and Properties

For any dimension d : ℕ, linkstones_hypercube d is the impartial game of LinkStones linkstones_game (hypercube_graph d) played on the d-dimensional hypercube graph with vertex type Fin d → Bool.
-/

/-- The game of LinkStones on the d-dimensional hypercube graph Q_d. -/
noncomputable def linkstones_hypercube (d : ℕ) : ImpartialGame (Finset (Fin d → Bool)) := linkstones_game (hypercube_graph d)
