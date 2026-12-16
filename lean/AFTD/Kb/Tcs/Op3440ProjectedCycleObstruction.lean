import AFTD.Prelude

/-!
# op3440_projected_cycle_obstruction

Topic: graphs   Node: 6530c63834e8

Provenance: helper lemma. OP-3440 campaign, arXiv:2612.14683, Section 2. Experiments 63487, 63488, 63489, 63493 and 63494. Obstruction to a shortcut for op3440_blue_twin_matching in coincident orders.

Take a cyclic order of twelve positions indexed from zero, with two ports at each i labeled i and i+12. On these ports put the 23 links listed in the definition of linked. Every bit labeling constant on those links is constant. Nevertheless the following system is infeasible. Choose some of the projected links 08, 09, 13, 26, 35, 36, 39, 3-10, 49, 79, 9-11 in that order, at least one, with the number incident to each position equal to the number of omitted base edges there. Count each projected link at most once. At most one chosen link can meet position 3 away from 36, and at most one can meet 9 away from 09. Require at least one retained or chosen edge across each of the seven cuts in feasible. These are necessary conditions for a different Hamilton cycle on the positions using each port at most once.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Twelve

def linked (f : Fin 24 → Bool) : Prop :=
  f 0 = f 9 ∧
  f 0 = f 20 ∧
  f 0 = f 21 ∧
  f 1 = f 3 ∧
  f 2 = f 6 ∧
  f 2 = f 18 ∧
  f 3 = f 5 ∧
  f 3 = f 9 ∧
  f 3 = f 10 ∧
  f 3 = f 13 ∧
  f 3 = f 17 ∧
  f 3 = f 18 ∧
  f 3 = f 22 ∧
  f 4 = f 9 ∧
  f 6 = f 14 ∧
  f 6 = f 15 ∧
  f 7 = f 9 ∧
  f 8 = f 12 ∧
  f 9 = f 11 ∧
  f 9 = f 12 ∧
  f 9 = f 16 ∧
  f 9 = f 19 ∧
  f 9 = f 23

def feasible (g : Fin 12 → ℕ) (x : Fin 11 → ℕ) : Prop :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 > 0 ∧
  x 0 ≤ 1 ∧
  x 1 ≤ 1 ∧
  x 2 ≤ 1 ∧
  x 3 ≤ 1 ∧
  x 4 ≤ 1 ∧
  x 5 ≤ 1 ∧
  x 6 ≤ 1 ∧
  x 7 ≤ 1 ∧
  x 8 ≤ 1 ∧
  x 9 ≤ 1 ∧
  x 10 ≤ 1 ∧
  g 0 ≤ 1 ∧
  g 1 ≤ 1 ∧
  g 2 ≤ 1 ∧
  g 3 ≤ 1 ∧
  g 4 ≤ 1 ∧
  g 5 ≤ 1 ∧
  g 6 ≤ 1 ∧
  g 7 ≤ 1 ∧
  g 8 ≤ 1 ∧
  g 9 ≤ 1 ∧
  g 10 ≤ 1 ∧
  g 11 ≤ 1 ∧
  g 11 + g 0 = x 0 + x 1 ∧
  g 0 + g 1 = x 2 ∧
  g 1 + g 2 = x 3 ∧
  g 2 + g 3 = x 2 + x 4 + x 5 + x 6 + x 7 ∧
  g 3 + g 4 = x 8 ∧
  g 4 + g 5 = x 4 ∧
  g 5 + g 6 = x 3 + x 5 ∧
  g 6 + g 7 = x 9 ∧
  g 7 + g 8 = x 0 ∧
  g 8 + g 9 = x 1 + x 6 + x 8 + x 9 + x 10 ∧
  g 9 + g 10 = x 7 ∧
  g 10 + g 11 = x 10 ∧
  x 2 + x 4 + x 6 + x 7 ≤ 1 ∧
  x 6 + x 8 + x 9 + x 10 ≤ 1 ∧
  g 8 + g 11 < 2 + x 1 + x 6 + x 7 + x 8 + x 9 ∧
  g 6 + g 9 < 2 + x 0 + x 1 + x 6 + x 8 + x 10 ∧
  g 3 + g 9 < 2 + x 0 + x 1 + x 3 + x 4 + x 5 + x 6 + x 10 ∧
  g 2 + g 5 + g 8 + g 11 < 4 + x 1 + x 2 + x 5 + x 9 ∧
  g 2 + g 5 < 2 + x 2 + x 5 + x 6 + x 7 + x 8 ∧
  g 0 + g 3 < 2 + x 3 + x 4 + x 5 + x 6 + x 7 ∧
  g 0 + g 6 < 2 + x 6 + x 7 + x 8

end OP3440.Twelve

open OP3440.Twelve in
theorem op3440_projected_cycle_obstruction :
    (∀ f, linked f → ∀ i, f i = f 0) ∧ ∀ g x, ¬ feasible g x := by
  constructor
  · intro f h i
    unfold linked at h
    fin_cases i <;> simp only [Fin.reduceFinMk] <;> grind
  intro g x h
  unfold feasible at h
  grind
