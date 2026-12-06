import AFTD.Prelude

/-!
# bomb_expected_cross

Topic: online_algorithms   Node: 49234ab85894

Provenance: original. Related work: knowledgebase, OP-3083

The expected number of cross-hub matches in random-decision-order greedy matching on the bomb graph with x hubs on one side and y hubs on the other, as a real number in ℝ, defined recursively by: 0 if x = 0 or y = 0, and (1/2) * (1 + bomb_expected_cross x y) + ((x + 1) / (2 * (x + 1 + y + 1))) * bomb_expected_cross x (y + 1) + ((y + 1) / (2 * (x + 1 + y + 1))) * bomb_expected_cross (x + 1) y for x + 1 and y + 1.
-/

/-- The expected number of cross-hub matches in random-decision-order greedy matching on the bomb graph with x and y hubs remaining. -/
noncomputable def bomb_expected_cross : ℕ → ℕ → ℝ := fun x y =>
  match x, y with
  | 0, _ => 0
  | _ + 1, 0 => 0
  | x + 1, y + 1 =>
    (1 / 2 : ℝ) * (1 + bomb_expected_cross x y) +
    (((x + 1 : ℝ) / (2 * ((x + 1 : ℝ) + (y + 1 : ℝ)))) * bomb_expected_cross x (y + 1)) +
    (((y + 1 : ℝ) / (2 * ((x + 1 : ℝ) + (y + 1 : ℝ)))) * bomb_expected_cross (x + 1) y)
termination_by x y => x + y
