import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaArcDefect

/-!
# is_universal_for_complete_graph

Topic: fair_division   Node: dcc27073792c

Provenance: formalization of a published result. Source: arXiv:2611.41596, Section 2.1 & Theorem 2.7

Given natural numbers n and m and a picking sequence W : Fin m → Fin n, is_universal_for_complete_graph n m W asserts that for all i j : Fin n with i ≠ j and every proof hj that {t : Fin m | W t = j} is nonempty, borda_arc_defect n m W i j hj ≤ 0.
-/

/-- A picking word is universal for the complete graph K_n if every arc with nonempty target has nonpositive defect. -/
def is_universal_for_complete_graph (n m : ℕ) (W : Fin m → Fin n) : Prop :=
  ∀ (i j : Fin n), i ≠ j → ∀ (hj : (Finset.univ.filter (fun (t : Fin m) => W t = j)).Nonempty),
    borda_arc_defect n m W i j hj ≤ 0
