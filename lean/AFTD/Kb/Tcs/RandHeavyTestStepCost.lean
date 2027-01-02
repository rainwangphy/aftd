import AFTD.Prelude
import AFTD.Kb.Tcs.RandHeavyTestProb

/-!
# rand_heavy_test_step_cost

Topic: online_algorithms   Node: 9aaac6e13660

Provenance: formalization of a published result. Source: arXiv:2612.41539, A tighter analysis of randomized cycle exploration, Definition 1

The recursively defined function `rand_heavy_test_step_cost α a d_path edges` computes the expected remaining exploration cost of RandHeavyTest_α: if `edges` is empty, the cost is 0; if `edges` is a singleton `[e]`, the cost is `min a (d_path + e)` to return to the start; and if `edges` has at least two elements `b :: b' :: rest` with last element `c`, setting `d = d_path + c` and `p = rand_heavy_test_prob α a b d`, the expected cost is `p * cost_dir + (1 - p) * cost_back`, where `cost_dir = b + rand_heavy_test_step_cost α (a + b) d_path (b' :: rest)` and `cost_back = (a + d_path + c) + rand_heavy_test_step_cost α (d_path + c) a (b :: (b' :: rest).dropLast).reverse`.
-/

/-- Expected remaining exploration cost of RandHeavyTest_α on a list of cycle edges. -/
noncomputable def rand_heavy_test_step_cost (α a d_path : ℝ) : (edges : List ℝ) → ℝ
  | [] => 0
  | [e] => min a (d_path + e)
  | b :: b' :: rest =>
    let c := (b' :: rest).getLast (List.cons_ne_nil b' rest)
    let d := d_path + c
    let p := rand_heavy_test_prob α a b d
    let cost_dir := b + rand_heavy_test_step_cost α (a + b) d_path (b' :: rest)
    let cost_back := (a + d_path + c) +
      rand_heavy_test_step_cost α (d_path + c) a (b :: (b' :: rest).dropLast).reverse
    p * cost_dir + (1 - p) * cost_back
termination_by edges => edges.length
