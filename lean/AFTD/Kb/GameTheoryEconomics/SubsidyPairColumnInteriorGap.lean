import AFTD.Prelude

/-!
# subsidy_pair_column_interior_gap

Topic: fair_division   Node: b15be0fbd0b1

Provenance: original. Related work: OP-4525, IN-3117. Price dependence on a fixed pair. Experiments 89611, 89613 and 89615.

Let a,b,c be reals at most 2,2,0 respectively. For three real triples let W be the maximum of the six sums of a first, a second and a third coordinate, taking one coordinate from each triple. Set P=(a,b,c), X=(0,0,1), Y=(2,0,0), Z=(0,2,1), O=(0,0,0). Call (B,x,y) bad if the minimum of W(B,x,y) and W(P,x,y) is strictly below the maximum of W(P,B,x) and W(P,B,y). All four triples (X,Y,Z), (O,X,Z), (X,X,Y), (O,X,X) are bad if and only if a>1 and 0<b<a.
-/

set_option maxHeartbeats 1600000

theorem subsidy_pair_column_interior_gap (a b c : ℝ) (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 0) :
    let W := fun (s t u : ℝ × ℝ × ℝ) =>
      max (max (s.1 + t.2.1 + u.2.2) (s.1 + u.2.1 + t.2.2))
        (max (max (t.1 + s.2.1 + u.2.2) (t.1 + u.2.1 + s.2.2))
             (max (u.1 + s.2.1 + t.2.2) (u.1 + t.2.1 + s.2.2)))
    let P := (a,b,c)
    let X : ℝ × ℝ × ℝ := (0,0,1)
    let Y : ℝ × ℝ × ℝ := (2,0,0)
    let Z : ℝ × ℝ × ℝ := (0,2,1)
    let O : ℝ × ℝ × ℝ := (0,0,0)
    let bad := fun B x y => min (W B x y) (W P x y) < max (W P B x) (W P B y)
    (bad X Y Z ∧ bad O X Z ∧ bad X X Y ∧ bad O X X) ↔ 1 < a ∧ 0 < b ∧ b < a := by
  norm_num [min_lt_iff, max_lt_iff, lt_max_iff]
  grind
