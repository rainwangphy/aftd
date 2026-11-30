import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedOnlineHittingAlgorithm

/-!
# exists_randomized_online_hitting_algorithm

Topic: online_algorithms   Node: 01607776257e

Provenance: helper lemma. arXiv:2611.31034, Definition 4

For any ambient type α, request type Req, finite ground set P : Finset α, and hitting relation hits : α → Req → Prop, there exists a valid RandomizedOnlineHittingAlgorithm.
-/

/-- Sanity lemma: every finite ground set admits a valid randomized online hitting algorithm. -/
theorem exists_randomized_online_hitting_algorithm (α Req : Type*) (P : Finset α)
    (hits : α → Req → Prop) :
    Nonempty (RandomizedOnlineHittingAlgorithm α Req P hits) := ⟨⟨PUnit, inferInstance, MeasureTheory.Measure.dirac PUnit.unit, inferInstance,
    fun _ _ => P, fun _ _ => Finset.Subset.refl _, fun _ _ _ => Finset.Subset.refl _,
    fun _ _ _ _ ⟨p, hp, hpR⟩ => ⟨p, hp, hpR⟩, fun _ => measurable_const⟩⟩
