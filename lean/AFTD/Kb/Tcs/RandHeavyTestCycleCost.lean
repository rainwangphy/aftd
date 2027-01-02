import AFTD.Prelude
import AFTD.Kb.Tcs.RandHeavyTestStepCost

/-!
# rand_heavy_test_cycle_cost

Topic: online_algorithms   Node: 4abe266756c5

Provenance: formalization of a published result. Source: arXiv:2612.41539, A tighter analysis of randomized cycle exploration, Definition 1

Given parameter α, a list `edges : List ℝ` of cycle edge weights, and a proof `h : 3 ≤ edges.length`, `rand_heavy_test_cycle_cost α edges h` is the total expected exploration cost: if the first edge `edges.head` is at most the last edge `edges.getLast`, the agent traverses the first edge and recursively explores `edges.tail` with initial state `a = edges.head` and `d_path = 0`; otherwise, the agent traverses the last edge and recursively explores `edges.dropLast.reverse` with initial state `a = edges.getLast` and `d_path = 0`.
-/

/-- Total expected exploration cost of RandHeavyTest_α on a weighted cycle. -/
noncomputable def rand_heavy_test_cycle_cost (α : ℝ) (edges : List ℝ) (h : 3 ≤ edges.length) : ℝ :=
  have h_ne : edges ≠ [] := by intro he; rw [he] at h; contradiction
  let w0 := edges.head h_ne
  let wn := edges.getLast h_ne
  if w0 ≤ wn then
    w0 + rand_heavy_test_step_cost α w0 0 (edges.tail)
  else
    wn + rand_heavy_test_step_cost α wn 0 (edges.dropLast.reverse)
