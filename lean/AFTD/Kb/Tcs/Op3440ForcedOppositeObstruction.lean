import AFTD.Prelude

/-!
# op3440_forced_opposite_obstruction

Topic: graphs   Node: 925ddae5ffe9

Provenance: helper lemma. OP-3440 campaign, arXiv:2612.14683, Section 2. Experiments 63510 and 63512 on the shortest walk meeting every tight tour. Forced separation in every complementary pair does not suffice for a one-link switch.

In the orders 012345 and 013254 index steps from zero. Give each step a Boolean color at its start, and require opposite colors on parallel pairs and opposite colors on the remaining two incidences at each site. Red step 1 and blue step 5 necessarily have opposite colors. Instead reverse the colors at the far ends of exactly those two tracks before imposing the incidence constraints. Join the ends of each color of the two reversed tracks. Some color fails to cross the cut separating sites 0 and 1 from the rest by these joins and the intact tracks.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Six
abbrev Sides := Fin 6 → Bool

def opposite (x y : Bool) := x ≠ y

def demand (r b : Sides) : Prop :=
  opposite (r 0) (b 0) ∧ opposite (r 2) (b 2) ∧ opposite (r 4) (b 4) ∧
  opposite (r 5) (b 5) ∧ opposite (r 1) (b 1) ∧ opposite (r 1) (b 3) ∧
  opposite (r 3) (b 1) ∧ opposite (r 3) (b 5) ∧ opposite (r 5) (b 3)

def paired (r b : Sides) : Prop :=
  opposite (r 0) (b 0) ∧ opposite (r 2) (b 2) ∧ opposite (r 4) (b 4) ∧
  opposite (r 5) (!b 5) ∧ opposite (r 1) (b 1) ∧ opposite (!r 1) (b 3) ∧
  opposite (r 3) (b 1) ∧ opposite (r 3) (b 5) ∧ opposite (r 5) (b 3)

def crosses (r b : Sides) (d : Bool) : Prop :=
  r 5 = d ∨ b 1 = d ∨ (r 1 = d ∧ b 5 = d) ∨ (r 1 ≠ d ∧ b 5 ≠ d)

end OP3440.Six

open OP3440.Six in
theorem op3440_forced_opposite_obstruction (r b : Sides) :
    (demand r b → r 1 ≠ b 5) ∧ (paired r b → ¬ ∀ d, crosses r b d) := by
  constructor
  · intro h
    exact (by decide : ∀ i j k l : Bool, i ≠ j → k ≠ j → k ≠ l → i ≠ l)
      _ _ _ _ h.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
  intro h hc
  have hh := hc (r 1)
  unfold crosses at hh
  have ne : r 1 ≠ b 5 := (by decide : ∀ i j k l : Bool, i ≠ j → k ≠ j → k ≠ l → i ≠ l)
    _ _ _ _ h.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
  have eq : r 5 = b 5 := (by decide : ∀ i j : Bool, i ≠ (!j) → i = j) _ _ h.2.2.2.1
  rcases hh with hh|hh|hh|hh
  · exact ne (hh.symm.trans eq)
  · exact h.2.2.2.2.1 hh.symm
  · exact ne hh.2.symm
  exact hh.1 rfl
