import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalWeightDeficitTwoOfTypeBounds
import AFTD.Kb.Tcs.FinsetTransversalDeficitLeTwoStructure
import AFTD.Kb.Tcs.UniformTransversalWeightCenterTriangleOverDisjoint
import AFTD.Kb.Tcs.UniformTransversalWeightFiveListsOverIsolated
import AFTD.Kb.Tcs.UniformTransversalWeightDeficitLeOne
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight

/-!
# uniform_transversal_weight_deficit_two_of_two_centers

Topic: combinatorics   Node: 31ff771465cc

Provenance: helper lemma. Assembly of the lower bound in arXiv:2612.00371v1, Theorem 7.11 / Corollary 7.5: the structure lemma and the types T, S and deficit at most one are proved in the knowledge base, so only Theorem 7.7 (type C, uniform_transversal_weight_two_centers_over_disjoint) remains as a hypothesis; with it uniform_transversal_deficit_two_variational_reduction and uniform_transversal_weight_deficit_two follow by one application.

Reduction of the deficit-two weight bound to its two-centre case. Let m, s be positive, V a finite type and A an indexed family of m subsets of V of size s (repetitions allowed) whose deficit, m minus the transversal number of the set H of distinct lists, equals two. Assume that every s-uniform finite family over V containing two distinct lists whose removal leaves pairwise disjoint lists has minimal-transversal weight at normalization s at least (1−exp(−1))². Then the minimal-transversal weight of H at normalization s is at least (1−exp(−1))².
-/

theorem uniform_transversal_weight_deficit_two_of_two_centers
    {V : Type*} [Fintype V] [DecidableEq V]
    (m s : ℕ) (hm : 0 < m) (hs : 0 < s) (A : Fin m → Finset V)
    (hu : ∀ i, (A i).card = s)
    (hδ : m - finset_transversal_number (Finset.univ.image A) = 2)
    (hC : ∀ H : Finset (Finset V), (∀ E ∈ H, E.card = s) → ∀ A D : Finset V, A ∈ H → D ∈ H →
      A ≠ D → ((H \ {A, D} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id →
      (1 - Real.exp (-1)) ^ 2 ≤ uniform_minimal_transversal_weight s H) :
    (1 - Real.exp (-1)) ^ 2 ≤ uniform_minimal_transversal_weight s (Finset.univ.image A) := by
  exact uniform_transversal_weight_deficit_two_of_type_bounds m s hm hs A hu hδ
    (fun H => finset_transversal_deficit_le_two_structure H) hC
    (fun H hu A T1 T2 T3 =>
      uniform_transversal_weight_center_triangle_over_disjoint s hs H hu A T1 T2 T3)
    (fun H hu K => uniform_transversal_weight_five_lists_over_isolated s hs H hu K)
    (fun H hu => uniform_transversal_weight_deficit_le_one s hs H hu)
