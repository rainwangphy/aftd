import AFTD.Prelude
import AFTD.Kb.Tcs.Op3880OddMatching
import AFTD.Kb.Tcs.Op3880EvenMatching

/-!
# op3880_c_odd

Topic: combinatorics   Node: e1acfbe5403c

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

The depth-L checkerboard network that starts with the full odd matching and alternates odd and even full matchings.
-/

/-- Depth-L checkerboard network starting with the odd matching. -/
def op3880_c_odd (n L : ℕ) : List (Finset ℕ) := (List.range L).map (fun t =>
    if t % 2 = 0 then op3880_odd_matching n else op3880_even_matching n)
