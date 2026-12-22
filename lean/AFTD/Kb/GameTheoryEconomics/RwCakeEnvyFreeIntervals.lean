import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.CakePieceValue

/-!
# rw_cake_envy_free_intervals

Topic: fair_division   Node: 9dc680cbf2db

Provenance: formalization of a published result. Source: Robertson-Webb query model as in A Deterministic Polynomial-Query Protocol for Envy-Free Cake Cutting, arXiv:2611.30002, and Aziz and Mackenzie, arXiv:1604.03655

Let n and c be natural numbers and let μ assign to every agent i in Fin n a measure μ i on ℝ (a MeasureTheory.Measure ℝ); interval values are the real-valued measures (μ i).real of closed intervals. The property of a protocol of type RwCakeProtocol n that every run on μ ends in a complete envy-free allocation with at most c intervals per agent is defined by recursion on the decision tree. A leaf with k, t and owner has the property if t(0) = 0, t(k) = 1, t(l) ≤ t(l+1) for every natural l < k, every agent owns at most c of the k pieces, and for all agents i, j the value cake_piece_value to i of the bundle of j is at most the value to i of the bundle of i. An Eval node for agent i and reals x, y has it if the subtree for the true answer, the real measure (μ i).real of [x, y], has it. A Cut node for agent i and reals x, a has it if the subtree for the answer `some y` has it for every real y with x ≤ y ≤ 1 for which (μ i).real of [x, y] equals a, and moreover, if there is no such y, the subtree for the answer `none` has it.
-/

def rw_cake_envy_free_intervals {n : ℕ} (c : ℕ) (μ : Fin n → MeasureTheory.Measure ℝ) : RwCakeProtocol n → Prop
  | .leaf k t owner => t 0 = 0 ∧ t k = 1 ∧ (∀ l < k, t l ≤ t (l + 1)) ∧
      (∀ i, (Finset.univ.filter fun l => owner l = i).card ≤ c) ∧
      ∀ i j, cake_piece_value μ k t owner i j ≤ cake_piece_value μ k t owner i i
  | .eval i x y next => rw_cake_envy_free_intervals c μ (next ((μ i).real (Set.Icc x y)))
  | .cut i x a next =>
      (∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) = a →
        rw_cake_envy_free_intervals c μ (next (some y))) ∧
      ((∀ y, x ≤ y → y ≤ 1 → (μ i).real (Set.Icc x y) ≠ a) →
        rw_cake_envy_free_intervals c μ (next none))
