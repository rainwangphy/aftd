import AFTD.Prelude

/-!
# uniform_electoral_share

Topic: equilibria   Node: 9d3b1354783f

Provenance: formalization of a published result. Source: arXiv:2612.23214, Section 2, specialized to the uniform electorate on [0,1]. Pure strategies are functions of the full history. Each player moves once.

Given a list xs of real entrant positions, including repetitions, and a real position x, define the uniform vote share at x. Let l be the right fold over xs starting at real 0, replacing accumulator t by max ((x+y)/2) t when the current real y is strictly less than x and retaining t otherwise. Let r be the right fold over xs starting at real 1, replacing t by min ((x+y)/2) t when x is strictly less than y and retaining t otherwise. Return (r-l) divided by the real cast of the list count of x in xs. This formula applies to all lists and positions, with division by zero giving zero if x is absent.
-/

noncomputable def uniform_electoral_share (xs : List ℝ) (x : ℝ) : ℝ :=
  let l := xs.foldr (fun y t => if y < x then max ((x + y) / 2) t else t) (0 : ℝ)
  let r := xs.foldr (fun y t => if x < y then min ((x + y) / 2) t else t) (1 : ℝ)
  (r - l) / (xs.count x : ℝ)
