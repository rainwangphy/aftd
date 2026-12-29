import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1IntersectingLayer
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyEnvelope
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1EnvelopeTransfer

/-!
# ef1_four_vacancy_intersecting_layer

Topic: fair_division   Node: 91ffc8a1d3b9

Provenance: original. Related work: Original. Related work: OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three arbitrary agents. For four agents see also https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/ for three agreeing rankings and a binary fourth.

Let m be any natural number. Take three real set valuations v on subsets of Fin m and a family D of these subsets. Off D all three scores agree pointwise. For every X and Y in D, even if equal, X and Y intersect. For every X in D and every g in X, erasing g from X gives a set outside D. Then EfVacant.second v holds. More explicitly, a seating partitions the m items among four slots, assigning three distinct slots to the three observers, and leaves the remaining slot spare. Each observer must pass the comparison with every slot including the spare, either directly or by deleting one item in total from either side. A shortening keeps a bundle unchanged or erases one of its items. There exists a seating in which each assigned bundle shares some shortening with the spare of some seating for v. The other seating, the shortening and the erased items may differ for each assigned bundle. The spare need not be empty.
-/

open Finset EfVacant EfEnvelope in
/-- All three slots can be covered when disagreements lie on nonadjacent intersecting bundles. -/
theorem ef1_four_vacancy_intersecting_layer {m : ℕ} (v : TripleProfile m)
    (D : Set (Bag m))
    (shared : ∀ X, X ∉ D → ∀ i j, v i X = v j X)
    (overlap : ∀ X ∈ D, ∀ Y ∈ D, ¬ Disjoint X Y)
    (layer : ∀ X ∈ D, ∀ g ∈ X, X.erase g ∉ D) :
    second v := by
  obtain ⟨w,cap,b,s⟩ := ef1_intersecting_layer v D shared overlap layer
  exact ef1_four_vacancy_envelope v w cap b s
