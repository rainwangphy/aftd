import AFTD.Prelude
import AFTD.Kb.Tcs.Op3880OddMatching
import AFTD.Kb.Tcs.Op3880EvenMatching

/-!
# op3880_c_even

Topic: combinatorics   Node: 9c6b99dc487d

Provenance: helper lemma. step towards op3880_checkerboard_parallel_swap_optimal_all_depths

The depth-L checkerboard network that starts with the full even matching and alternates even and odd full matchings.
-/

/-- Depth-L checkerboard network starting with the even matching. -/
def op3880_c_even (n L : ℕ) : List (Finset ℕ) := (List.range L).map (fun t =>
    if t % 2 = 0 then op3880_even_matching n else op3880_odd_matching n)
