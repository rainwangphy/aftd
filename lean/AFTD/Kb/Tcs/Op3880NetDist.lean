import AFTD.Prelude
import AFTD.Kb.Tcs.Op3880LayerDist
import AFTD.Kb.Tcs.Op3880ComposeDist

/-!
# op3880_net_dist

Topic: combinatorics   Node: 87fced3c65ae

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

Output distribution on S_n of a layered network (a list of matchings), obtained by convolving the fair-layer distributions from left to right.
-/

/-- Output distribution of a finite layered matching network on S_n. -/
def op3880_net_dist (n : ℕ) : List (Finset ℕ) → (Equiv.Perm (Fin n) → ℚ)
  | [] => fun σ => if σ = 1 then 1 else 0
  | M :: rest => fun σ =>
      op3880_compose_dist n (op3880_layer_dist n M) (op3880_net_dist n rest) σ
