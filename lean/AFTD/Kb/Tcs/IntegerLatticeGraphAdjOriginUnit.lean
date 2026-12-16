import AFTD.Prelude
import AFTD.Kb.Tcs.IntegerLatticeGraph
import AFTD.Kb.GameTheoryEconomics.EfxPairBlockedWitness

/-!
# integer_lattice_graph_adj_origin_unit

Topic: graphs   Node: 151b76ad42e5

Provenance: helper lemma. arXiv:2612.19418 Section 4

In the integer lattice graph of dimension $m$, the origin is adjacent to the $i$-th standard basis vector.
-/

/-- The origin is adjacent to unit coordinate vectors in the integer lattice graph. -/
theorem integer_lattice_graph_adj_origin_unit (m : ℕ) (i : Fin m) :
    (integer_lattice_graph m).Adj 0 (fun j => if j = i then 1 else 0) := by first | exact efx_pair_blocked_witness | (apply efx_pair_blocked_witness <;> assumption) | (apply efx_pair_blocked_witness <;> simp_all) | simpa using efx_pair_blocked_witness | (simp only [integer_lattice_graph] at *; first | exact efx_pair_blocked_witness | (apply efx_pair_blocked_witness <;> assumption) | (apply efx_pair_blocked_witness <;> simp_all) | simpa using efx_pair_blocked_witness)
