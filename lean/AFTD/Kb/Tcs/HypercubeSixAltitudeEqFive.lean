import AFTD.Prelude
import AFTD.Kb.Tcs.HypercubeSixHasAltitudeAtLeastFive
import AFTD.Kb.Tcs.HypercubeSixHasAltitudeAtMostFive
import AFTD.Kb.Tcs.IsAltitude
import AFTD.Kb.Tcs.BooleanHypercubeGraph
import AFTD.Kb.Tcs.BooleanHypercubeGraphEdgeSetFintype
import AFTD.Kb.Tcs.HasIncreasingPath
import AFTD.Kb.Tcs.HasAltitudeAtLeast
import AFTD.Kb.Tcs.HasAltitudeAtMost

/-!
# hypercube_six_altitude_eq_five

Topic: graphs   Node: 6238c7af4269

Provenance: original. Related work: OP-4696, arXiv:2612.43876 Section 6, Question 2. The paper leaves the choice between four and five open. The lower bound here combines a count of directed edges with a Hamming distance argument. The upper bound uses Theorems 15 and 5.

For the six-dimensional Boolean hypercube graph, isAltitude (boolean_hypercube_graph 6) 5 holds and isAltitude (boolean_hypercube_graph 6) 4 is false.
-/

theorem hypercube_six_altitude_eq_five :
    isAltitude (boolean_hypercube_graph 6) 5 ∧ ¬ isAltitude (boolean_hypercube_graph 6) 4 := by
  refine ⟨⟨hypercube_six_has_altitude_at_least_five, hypercube_six_has_altitude_at_most_five⟩, ?_⟩
  rintro ⟨_,σ,hσ⟩
  exact hσ (hypercube_six_has_altitude_at_least_five σ)
