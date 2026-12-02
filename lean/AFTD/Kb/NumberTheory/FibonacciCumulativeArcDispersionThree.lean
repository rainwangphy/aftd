import AFTD.Prelude
import AFTD.Kb.NumberTheory.MinCumulativeArcDispersion
import AFTD.Kb.NumberTheory.CumulativeArcDispersion

/-!
# fibonacci_cumulative_arc_dispersion_three

Topic: elementary_number_theory   Node: bc17007a736a

Provenance: helper lemma. arXiv:2611.40197 Sec. 9, Open question 3

The minimal cumulative circular arc-length dispersion min_cumulative_arc_dispersion (Nat.fib 3) equals cumulative_arc_dispersion (Nat.fib 3) (Nat.fib 2).
-/

/-- Base case n = 3 of OP-2708: m(F_3) = Phi(F_3, F_2). -/
theorem fibonacci_cumulative_arc_dispersion_three :
    min_cumulative_arc_dispersion (Nat.fib 3) =
      cumulative_arc_dispersion (Nat.fib 3) (Nat.fib 2) := rfl
