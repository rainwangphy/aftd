import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourEqualLayerSecretive

/-!
# ef1_four_equal_layer

Topic: fair_division   Node: 6d3d3573527a

Provenance: helper lemma. For ef1_four_equal_layer_secretive. OP-4560, Section 6 of https://hexagonmath.org/2612.03439v2. For the secretive guarantee with monotone goods see https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf, pp. 6–7. The balanced construction uses the two-color matching bound discussed at https://web.math.princeton.edu/~nalon/PDFS/Publications/The%20chromatic%20number%20of%20Kneser%20hypergraphs.pdf#page=2.

For any item count and four arbitrary real set valuations, if each agent except agent zero is indifferent among all subsets of size floor(m/4), there is a complete EF1 allocation with a single deletion in total per comparison.
-/

theorem ef1_four_equal_layer {m : ℕ}
    (v : Fin 4 → Finset (Fin m) → ℝ)
    (h : ∀ i : Fin 3, ∃ u : ℝ, ∀ A : Finset (Fin m), A.card = m/4 → v i.succ A = u) :
    ∃ a : Fin m → Fin 4, ∀ i j : Fin 4,
      let A : Fin 4 → Finset (Fin m) := fun k => Finset.univ.filter (fun g => a g = k)
      v i (A j) ≤ v i (A i) ∨
        ∃ g ∈ A i ∪ A j, v i ((A j).erase g) ≤ v i ((A i).erase g) := by
  exact EfBalanced.realize v (ef1_four_equal_layer_secretive _ h)
