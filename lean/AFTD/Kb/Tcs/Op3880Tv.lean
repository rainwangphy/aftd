import AFTD.Prelude
import AFTD.Kb.Tcs.Op3880NetDist

/-!
# op3880_tv

Topic: combinatorics   Node: 168459d3f059

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

Total variation distance, expressed as half the L¹ distance, from the network output distribution to the uniform distribution on S_n.
-/

/-- Total variation distance from the output distribution of a network to uniform on S_n. -/
def op3880_tv (n : ℕ) (net : List (Finset ℕ)) : ℚ := (1 / 2 : ℚ) * ∑ σ : Equiv.Perm (Fin n),
    |op3880_net_dist n net σ - 1 / (n.factorial : ℚ)|
