import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniformElectoralShare

/-!
# uniform_electoral_payoff

Topic: equilibria   Node: ae70d7827789

Provenance: formalization of a published result. Source: arXiv:2612.23214, Section 2, specialized to the uniform electorate on [0,1]. Pure strategies are functions of the full history. Each player moves once.

Define the real payoff for action a of type Option ℝ in a terminal profile o of type List (Option ℝ). Match on a. For none return zero. For some x let xs be o.filterMap id, the list of all entrant positions including repeats, and let v be uniform_electoral_share xs. If the list test xs.all (fun y => decide (v y ≤ v x)) succeeds, return 1 divided by the real cast of the count of v x in xs.map v. Otherwise return -1. There are no validity tests on the inputs. The game uses this function for actions occurring in the profile.
-/

noncomputable def uniform_electoral_payoff (a : Option ℝ) (o : List (Option ℝ)) : ℝ :=
  match a with
  | none => 0
  | some x =>
    let xs := o.filterMap id
    let v := uniform_electoral_share xs
    if xs.all (fun y => decide (v y ≤ v x)) then
      1 / ((xs.map v).count (v x) : ℝ)
    else -1
