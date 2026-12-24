import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_six_guest_offers

Topic: fair_division   Node: fc7f39fa11b9

Provenance: helper lemma. Helper for cake_four_one_pair_query_bound, OP-4191, session 7. Experiment 76864 with cake_guest_menu. The six sets of inequalities are necessary for an unqueried guest to escape all six divisions. See state/campaigns/bounded_envy_free_two_intervals/session7.md.

In a linearly ordered field let p,x,y,z be four main scores, a,b,c,d four bonus scores, and u,v a repartition of a+b with u at least a. The following six conditions are inconsistent. First, p+a beats each of x+b,y+c,z+d strictly. Second, p+b beats x+d strictly. Third, one of x+a,y+b,z+d strictly beats p+c. Fourth, one of x+a,y+c,z+b strictly beats p+d. Fifth, p+d beats z+c strictly. Sixth, one of x+d,z+c strictly beats both p+u and y+v.
-/

theorem cake_six_guest_offers {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p x y z a b c d u v : K) (hu : a ≤ u) (hv : u + v = a + b)
    (h1 : p+a > x+b ∧ p+a > y+c ∧ p+a > z+d)
    (h2 : p+b > x+d)
    (h3 : p+c < x+a ∨ p+c < y+b ∨ p+c < z+d)
    (h4 : p+d < x+a ∨ p+d < y+c ∨ p+d < z+b)
    (h5 : p+d > z+c)
    (h6 : (x+d > p+u ∧ x+d > y+v) ∨ (z+c > p+u ∧ z+c > y+v)) :
    False := by
  obtain ⟨hx, hy, hz⟩ := h1
  rcases h6 with ⟨h6a, h6b⟩ | ⟨h6a, h6b⟩ <;>
    rcases h3 with h3a | h3b | h3c <;>
    rcases h4 with h4a | h4b | h4c <;>
    linarith
